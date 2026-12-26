module

public import Lean

@[expose] public section


/-! Arithmetic certification for the repeated-copy insertion construction.
    The proofs are universal, not bounded tests. This file does not itself
    model a graph or establish that its original edges have graceful weights. -/
namespace SpiderArithmetic

def reflect (z i : Nat) : Nat := z - 1 - i

theorem reflect_lt {z i : Nat} (hi : i < z) : reflect z i < z := by
  unfold reflect
  omega

theorem reflect_involution {z i : Nat} (hi : i < z) :
    reflect z (reflect z i) = i := by
  unfold reflect
  omega

/-- The absolute difference of two natural labels. -/
def gap (x y : Nat) : Nat := (x - y) + (y - x)

theorem gap_symm (x y : Nat) : gap x y = gap y x := by
  simp [gap, Nat.add_comm]

theorem gap_bounds {t x y : Nat} (hx : x < t) (hy : y < t) :
    gap x y < t := by
  unfold gap
  omega

theorem gap_pos {x y : Nat} (h : x ≠ y) : 0 < gap x y := by
  unfold gap
  omega

/-- Coordinates of a block of t labels: block index j and reversed rank g. -/
def newLabel (p t j g : Nat) : Nat := p + (t * j + (t - 1 - g))

theorem newLabel_formula {p t j g : Nat} (hp : 0 < p) (hg : g < t) :
    newLabel p t j g = p - 1 + t * (j + 1) - g := by
  unfold newLabel
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem block_mod {t j r : Nat} (hr : r < t) : (t * j + r) % t = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem block_div {t j r : Nat} (ht : 0 < t) (hr : r < t) :
    (t * j + r) / t = j := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem block_lt {t z j r : Nat} (hj : j < z) (hr : r < t) :
    t * j + r < t * z := by
  have h : j + 1 ≤ z := by omega
  have hmul := Nat.mul_le_mul_left t h
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem block_injective {t j₁ j₂ r₁ r₂ : Nat}
    (ht : 0 < t) (h₁ : r₁ < t) (h₂ : r₂ < t)
    (he : t * j₁ + r₁ = t * j₂ + r₂) :
    j₁ = j₂ ∧ r₁ = r₂ := by
  have hd := congrArg (fun x : Nat => x / t) he
  have hm := congrArg (fun x : Nat => x % t) he
  change (t * j₁ + r₁) / t = (t * j₂ + r₂) / t at hd
  change (t * j₁ + r₁) % t = (t * j₂ + r₂) % t at hm
  rw [block_div ht h₁, block_div ht h₂] at hd
  rw [block_mod h₁, block_mod h₂] at hm
  exact ⟨hd, hm⟩

/-- Each integer in the interval of newly inserted labels has coordinates. -/
theorem newLabel_surj {p t z x : Nat}
    (ht : 0 < t) (hl : p ≤ x) (hu : x < p + t * z) :
    ∃ j g : Nat, j < z ∧ g < t ∧ newLabel p t j g = x := by
  let m := x - p
  have hm : m < t * z := by
    dsimp [m]
    omega
  have hq : m / t < z := by
    apply (Nat.div_lt_iff_lt_mul ht).2
    simpa only [Nat.mul_comm] using hm
  have hr : m % t < t := Nat.mod_lt m ht
  refine ⟨m / t, t - 1 - m % t, hq, by omega, ?_⟩
  unfold newLabel
  have he : t - 1 - (t - 1 - m % t) = m % t := by omega
  rw [he, Nat.div_add_mod]
  dsimp [m]
  omega

theorem newLabel_range {p t z j g : Nat} (hj : j < z) (hg : g < t) :
    p ≤ newLabel p t j g ∧ newLabel p t j g < p + t * z := by
  unfold newLabel
  have hr : t - 1 - g < t := by omega
  have hh := block_lt hj hr
  omega

theorem newLabel_injective {p t j₁ j₂ g₁ g₂ : Nat} (ht : 0 < t)
    (hg₁ : g₁ < t) (hg₂ : g₂ < t)
    (he : newLabel p t j₁ g₁ = newLabel p t j₂ g₂) :
    j₁ = j₂ ∧ g₁ = g₂ := by
  unfold newLabel at he
  have h : t * j₁ + (t - 1 - g₁) = t * j₂ + (t - 1 - g₂) := by omega
  have hi := block_injective ht (show t - 1 - g₁ < t by omega)
    (show t - 1 - g₂ < t by omega) h
  exact ⟨hi.1, by have hh := hi.2; omega⟩

/-- Root edges have precisely the positive multiples of t. -/
theorem root_edge {p t i a : Nat} (ha : a < p) (hta : a < t) :
    gap (newLabel p t i a) (p - 1 - a) = t * (i + 1) := by
  unfold newLabel gap
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem root_weight_range {t z i : Nat} (ht : 0 < t) (hi : i < z) :
    0 < t * (i + 1) ∧ t * (i + 1) ≤ t * z ∧ t * (i + 1) % t = 0 := by
  exact ⟨Nat.mul_pos ht (by omega), Nat.mul_le_mul_left t (by omega),
    Nat.mul_mod_right _ _⟩

theorem root_weight_surj {t z x : Nat} (ht : 0 < t)
    (hx : 0 < x) (hu : x ≤ t * z) (hm : x % t = 0) :
    ∃ i : Nat, i < z ∧ t * (i + 1) = x := by
  have he := Nat.div_add_mod x t
  rw [hm, Nat.add_zero] at he
  have hq : 0 < x / t := by
    by_cases h0 : x / t = 0
    · rw [h0, Nat.mul_zero] at he
      omega
    · exact Nat.pos_of_ne_zero h0
  have hqz : x / t ≤ z := by
    by_cases hlt : z < x / t
    · have hh := Nat.mul_lt_mul_of_pos_left hlt ht
      omega
    · omega
  exact ⟨x / t - 1, by omega, by
    rw [show x / t - 1 + 1 = x / t by omega, he]⟩

theorem root_weight_injective {t i j : Nat} (ht : 0 < t)
    (he : t * (i + 1) = t * (j + 1)) : i = j := by
  have h := Nat.mul_left_cancel ht he
  omega

/-- Shifting the high side of an old alpha-labeled tree raises all its
    edge differences by exactly the shift; low-side vertices are unchanged. -/
theorem old_edge_shift {x y s : Nat} (h : x ≤ y) :
    gap x (y + s) = gap x y + s := by
  unfold gap
  omega

theorem old_edge_range {b s d : Nat} (hd : 0 < d) (hu : d ≤ b) :
    s < d + s ∧ d + s ≤ b + s := by omega

theorem old_edge_surj {b s x : Nat} (hl : s < x) (hu : x ≤ b + s) :
    ∃ d : Nat, 0 < d ∧ d ≤ b ∧ d + s = x :=
  ⟨x - s, by omega, by omega, by omega⟩

/-- Each reflected pair yields the two signed offsets, in some order. -/
theorem pair_edge {p t i j x y : Nat} (hij : i < j)
    (hx : x < t) (hy : y < t) :
    let w := j - i
    let d := gap x y
    (gap (newLabel p t i x) (newLabel p t j y) = t * w - d ∧
     gap (newLabel p t j x) (newLabel p t i y) = t * w + d) ∨
    (gap (newLabel p t i x) (newLabel p t j y) = t * w + d ∧
     gap (newLabel p t j x) (newLabel p t i y) = t * w - d) := by
  dsimp
  have hji : j = i + (j - i) := by omega
  have hmul : t * j = t * i + t * (j - i) := by
    calc
      t * j = t * (i + (j - i)) := congrArg (fun u : Nat => t * u) hji
      _ = t * i + t * (j - i) := Nat.mul_add _ _ _
  have hw : t ≤ t * (j - i) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (show 1 ≤ j - i by omega)
  unfold newLabel gap
  omega

/-- With a central unpaired copy, translation and reversal preserve differences. -/
theorem central_edge {p t i x y : Nat} (hx : x < t) (hy : y < t) :
    gap (newLabel p t i x) (newLabel p t i y) = gap x y := by
  unfold newLabel gap
  omega

/-- The lower weight t*w-d is the block w-1 with reversed nonzero residue. -/
theorem pair_low_block {t w d : Nat} (hw : 0 < w)
    (_hd : 0 < d) (hdt : d < t) :
    t * w - d = t * (w - 1) + (t - d) := by
  have hw' : w = w - 1 + 1 := by omega
  have he : t * w = t * (w - 1) + t := by
    calc
      t * w = t * (w - 1 + 1) := congrArg (fun u : Nat => t * u) hw'
      _ = t * (w - 1) + t := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Band of a copy in the normalized assignment: the first copy of a
    reflected pair receives the lower interval, its partner the upper.
    For the middle copy in the odd case the band is zero. -/
def band (z i : Nat) : Nat :=
  if i < reflect z i then reflect z i - i - 1
  else if reflect z i < i then i - reflect z i
  else 0

theorem band_range {z i : Nat} (hi : i < z) : band z i < z := by
  unfold band
  unfold reflect
  split
  · omega
  · split <;> omega

theorem band_injective {z i j : Nat} (hi : i < z) (hj : j < z)
    (h : band z i = band z j) : i = j := by
  unfold band reflect at h
  by_cases il : i < z - 1 - i
  · rw [if_pos il] at h
    by_cases jl : j < z - 1 - j
    · rw [if_pos jl] at h
      omega
    · rw [if_neg jl] at h
      split at h <;> omega
  · rw [if_neg il] at h
    by_cases jl : j < z - 1 - j
    · rw [if_pos jl] at h
      split at h
      · omega
      · omega
    · rw [if_neg jl] at h
      by_cases ir : z - 1 - i < i
      · rw [if_pos ir] at h
        split at h <;> omega
      · rw [if_neg ir] at h
        split at h <;> omega

theorem band_surj {z q : Nat} (hq : q < z) : ∃ i : Nat, i < z ∧ band z i = q := by
  by_cases hp : (z - 1 - q) % 2 = 0
  · let i := (z - 1 + q) / 2
    have hi : i < z := by dsimp [i]; omega
    refine ⟨i, hi, ?_⟩
    unfold band reflect
    dsimp [i]
    split
    · omega
    · split <;> omega
  · let i := (z - 2 - q) / 2
    have hi : i < z := by dsimp [i]; omega
    refine ⟨i, hi, ?_⟩
    unfold band reflect
    dsimp [i]
    split <;> omega

/-- Each paired band receives all nonzero residues exactly once. -/
def residue (t z i d : Nat) : Nat :=
  if i < reflect z i then t - d else d

theorem residue_range {t z i d : Nat} (hd : 0 < d) (hdt : d < t) :
    0 < residue t z i d ∧ residue t z i d < t := by
  unfold residue
  split <;> omega

theorem residue_injective {t z i d₁ d₂ : Nat}
    (hd₁ : d₁ < t) (hd₂ : d₂ < t)
    (he : residue t z i d₁ = residue t z i d₂) : d₁ = d₂ := by
  unfold residue at he
  by_cases hh : i < reflect z i
  · rw [if_pos hh, if_pos hh] at he
    omega
  · simpa only [if_neg hh] using he

theorem residue_surj {t z i r : Nat} (h₀ : 0 < r) (hrt : r < t) :
    ∃ d, 0 < d ∧ d < t ∧ residue t z i d = r := by
  by_cases h : i < reflect z i
  · refine ⟨t-r, by omega, by omega, ?_⟩
    unfold residue
    rw [if_pos h]
    omega
  · exact ⟨r, h₀, hrt, by simp [residue, h]⟩

def internalWeight (t z i d : Nat) : Nat :=
  t * band z i + residue t z i d

/-- Internal-edge weights, in normalized pair order, lie in the target
    interval and are never multiples of the leg size. -/
theorem internal_range {t z i d : Nat}
    (hi : i < z) (hd : 0 < d) (hdt : d < t) :
    0 < internalWeight t z i d ∧ internalWeight t z i d < t * z ∧
    internalWeight t z i d % t ≠ 0 := by
  have hb := band_range hi
  have hr := residue_range (z := z) (i := i) hd hdt
  unfold internalWeight
  exact ⟨by omega, block_lt hb hr.2, by rw [block_mod hr.2]; omega⟩

/-- In the ordered-label case, the lower-index actual copy takes the
    lower weight and its reflected partner takes the upper weight. -/
theorem pair_edge_ordered {p t i j x y : Nat} (hij : i < j)
    (hx : x < t) (hy : y < t) (hxy : x ≤ y) :
    gap (newLabel p t i x) (newLabel p t j y) = t * (j-i) - gap x y ∧
    gap (newLabel p t j x) (newLabel p t i y) = t * (j-i) + gap x y := by
  have hji : j = i + (j - i) := by omega
  have hmul : t * j = t * i + t * (j - i) := by
    calc
      t * j = t * (i + (j - i)) := congrArg (fun u : Nat => t * u) hji
      _ = t * i + t * (j - i) := Nat.mul_add _ _ _
  have hw : t ≤ t * (j - i) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (show 1 ≤ j - i by omega)
  unfold newLabel gap
  omega

theorem internal_lower {t z i d : Nat} (hi : i < reflect z i)
    (hd : 0 < d) (hdt : d < t) :
    internalWeight t z i d = t * (reflect z i - i) - d := by
  unfold internalWeight band residue
  rw [if_pos hi, if_pos hi, pair_low_block (show 0 < reflect z i - i by omega) hd hdt]

theorem internal_upper {t z i d : Nat} (hi : reflect z i < i) :
    internalWeight t z i d = t * (i - reflect z i) + d := by
  have hh : ¬ i < reflect z i := by omega
  simp [internalWeight, band, residue, hh, hi]

theorem internal_central {t z i d : Nat} (hi : reflect z i = i) :
    internalWeight t z i d = d := by
  simp [internalWeight, band, residue, hi]

/-- Internal edges in the actual definition of the inserted labeling.
    One vertex is in the even-depth part, the other in the odd-depth part. -/
def actualWeight (p t z i x y : Nat) : Nat :=
  gap (newLabel p t i x) (newLabel p t (reflect z i) y)

theorem actual_weight_ordered {p t z i x y : Nat}
    (hx : x < t) (hy : y < t) (hxy : x < y) :
    actualWeight p t z i x y = internalWeight t z i (gap x y) := by
  have hd := gap_pos (show x ≠ y by omega)
  have hdt := gap_bounds hx hy
  unfold actualWeight
  by_cases hlo : i < reflect z i
  · rw [internal_lower hlo hd hdt]
    exact (pair_edge_ordered hlo hx hy (Nat.le_of_lt hxy)).1
  · by_cases hhi : reflect z i < i
    · rw [internal_upper hhi]
      exact (pair_edge_ordered hhi hx hy (Nat.le_of_lt hxy)).2
    · have hmid : reflect z i = i := by omega
      rw [internal_central hmid, hmid]
      exact central_edge hx hy

/-- The swap of the two copies depends only on the orientation of the
    original edge, not on its copy index. -/
def orientIndex (z i x y : Nat) : Nat :=
  if x < y then i else reflect z i

theorem orient_range {z i x y : Nat} (hi : i < z) :
    orientIndex z i x y < z := by
  unfold orientIndex
  split
  · exact hi
  · exact reflect_lt hi

theorem orient_involution {z i x y : Nat} (hi : i < z) :
    orientIndex z (orientIndex z i x y) x y = i := by
  unfold orientIndex
  by_cases h : x < y
  · simp [h]
  · simp [h, reflect_involution hi]

/-- Direct equality between actual edge difference and normalized band
    weight, including the possible reflection of the copy index. -/
theorem actual_weight_eq {p t z i x y : Nat} (hi : i < z)
    (hx : x < t) (hy : y < t) (hne : x ≠ y) :
    actualWeight p t z i x y =
    internalWeight t z (orientIndex z i x y) (gap x y) := by
  by_cases h : x < y
  · simpa [orientIndex, h] using
      (actual_weight_ordered (p := p) (z := z) (i := i) hx hy h)
  · have hh : y < x := by omega
    have hr := actual_weight_ordered (p := p) (z := z) (i := reflect z i) hy hx hh
    unfold actualWeight at hr ⊢
    rw [reflect_involution hi, gap_symm y x] at hr
    rw [orientIndex, if_neg h, gap_symm (newLabel p t i x)]
    exact hr

/-- The assignment of a vertex to a label block is a permutation over
    the copy indices for either root-depth parity. -/
def vertexBlock (z i : Nat) (oddDepth : Bool) : Nat :=
  if oddDepth then reflect z i else i

theorem vertexBlock_range {z i : Nat} (hi : i < z) (o : Bool) :
    vertexBlock z i o < z := by
  cases o <;> simp [vertexBlock, hi, reflect_lt hi]

theorem vertexBlock_involution {z i : Nat} (hi : i < z) (o : Bool) :
    vertexBlock z (vertexBlock z i o) o = i := by
  cases o <;> simp [vertexBlock, reflect_involution hi]

/-- For each fixed original edge, actual weights fill exactly its
    normalized choices as its copy index varies. -/
theorem actual_weight_realizes_normalized {p t z j x y : Nat} (hj : j < z)
    (hx : x < t) (hy : y < t) (hne : x ≠ y) :
    ∃ i : Nat, i < z ∧
      actualWeight p t z i x y = internalWeight t z j (gap x y) := by
  refine ⟨orientIndex z j x y, orient_range hj, ?_⟩
  rw [actual_weight_eq (orient_range hj) hx hy hne, orient_involution hj]

/-- Every nonmultiple in the inserted interval is obtained. -/
theorem internal_surj {t z x : Nat} (ht : 0 < t)
    (_hx : 0 < x) (hu : x < t * z) (hm : x % t ≠ 0) :
    ∃ i d : Nat, i < z ∧ 0 < d ∧ d < t ∧ internalWeight t z i d = x := by
  have hq : x / t < z := by
    exact (Nat.div_lt_iff_lt_mul ht).2 (by simpa only [Nat.mul_comm] using hu)
  obtain ⟨i, hi, hb⟩ := band_surj hq
  obtain ⟨d, hd, hdt, hr⟩ :=
    residue_surj (z := z) (i := i) (r := x % t) (by omega) (Nat.mod_lt x ht)
  exact ⟨i, d, hi, hd, hdt, by
    unfold internalWeight
    rw [hb, hr, Nat.div_add_mod]⟩

/-- Distinct normalized choices never have the same internal-edge weight. -/
theorem internal_injective {t z i j d e : Nat}
    (hi : i < z) (hj : j < z)
    (hd : 0 < d) (hdt : d < t) (he : 0 < e) (het : e < t)
    (hw : internalWeight t z i d = internalWeight t z j e) :
    i = j ∧ d = e := by
  unfold internalWeight at hw
  have hr := (residue_range (z := z) (i := i) hd hdt).2
  have hs := (residue_range (z := z) (i := j) he het).2
  obtain ⟨hb, hrem⟩ := block_injective (show 0 < t by omega) hr hs hw
  have hij := band_injective hi hj hb
  subst j
  exact ⟨rfl, residue_injective hdt het hrem⟩

/-- All inserted positive weights are either root-edge or internal-edge
    weights, and the two classes are disjoint. -/
theorem inserted_cover {t z x : Nat} (ht : 0 < t) (hx : 0 < x)
    (hu : x ≤ t * z) :
    (∃ i : Nat, i < z ∧ t * (i + 1) = x) ∨
    (∃ i d : Nat, i < z ∧ 0 < d ∧ d < t ∧ internalWeight t z i d = x) := by
  by_cases hm : x % t = 0
  · exact Or.inl (root_weight_surj ht hx hu hm)
  · have hl : x < t * z := by
      by_cases he : x = t * z
      · rw [he, Nat.mul_mod_right] at hm
        contradiction
      · omega
    exact Or.inr (internal_surj ht hx hl hm)

theorem inserted_disjoint {t z i j d : Nat} (hj : j < z)
    (hd : 0 < d) (hdt : d < t) :
    t * (i + 1) ≠ internalWeight t z j d := by
  intro h
  have hm := congrArg (fun x : Nat => x % t) h
  change (t * (i + 1)) % t = internalWeight t z j d % t at hm
  rw [Nat.mul_mod_right] at hm
  exact (internal_range hj hd hdt).2.2 hm.symm

/-- Arithmetic of the whole edge-weight interval, including shifted old
    labels. This is an exhaustive symbolic coverage theorem. -/
theorem full_cover {b t z x : Nat} (ht : 0 < t)
    (hx : 0 < x) (hu : x ≤ t * z + b) :
    (∃ d : Nat, 0 < d ∧ d ≤ b ∧ d + t * z = x) ∨
    (∃ i : Nat, i < z ∧ t * (i + 1) = x) ∨
    (∃ i d : Nat, i < z ∧ 0 < d ∧ d < t ∧ internalWeight t z i d = x) := by
  by_cases h : x ≤ t * z
  · exact Or.inr (inserted_cover ht hx h)
  · exact Or.inl (old_edge_surj (show t * z < x by omega) (by omega))

/-- Full actual new-vertex coordinate map. The parity function may be
    arbitrary; in the spider proof it is the parity of the distance from
    the root of the unique vertex with ordinary graceful rank g. -/
def actualVertex (p t z i g : Nat) (odd : Nat → Bool) : Nat :=
  newLabel p t (vertexBlock z i (odd g)) g

theorem actual_vertex_range {p t z i g : Nat} (odd : Nat → Bool)
    (hi : i < z) (hg : g < t) :
    p ≤ actualVertex p t z i g odd ∧ actualVertex p t z i g odd < p + t*z := by
  exact newLabel_range (vertexBlock_range hi (odd g)) hg

theorem actual_vertex_surj {p t z v : Nat} (odd : Nat → Bool) (ht : 0 < t)
    (hl : p ≤ v) (hu : v < p + t*z) :
    ∃ i g : Nat, i < z ∧ g < t ∧ actualVertex p t z i g odd = v := by
  obtain ⟨j, g, hj, hg, he⟩ := newLabel_surj ht hl hu
  refine ⟨vertexBlock z j (odd g), g, vertexBlock_range hj (odd g), hg, ?_⟩
  unfold actualVertex
  rw [vertexBlock_involution hj, he]

theorem actual_vertex_injective {p t z i j g h : Nat} (odd : Nat → Bool)
    (hi : i < z) (hj : j < z) (hg : g < t) (hh : h < t)
    (he : actualVertex p t z i g odd = actualVertex p t z j h odd) :
    i = j ∧ g = h := by
  unfold actualVertex at he
  obtain ⟨hb, hr⟩ := newLabel_injective (show 0 < t by omega) hg hh he
  subst h
  have hh := congrArg (fun x : Nat => vertexBlock z x (odd g)) hb
  change vertexBlock z (vertexBlock z i (odd g)) (odd g) =
         vertexBlock z (vertexBlock z j (odd g)) (odd g) at hh
  rw [vertexBlock_involution hi, vertexBlock_involution hj] at hh
  exact ⟨hh, rfl⟩

/-- Abstract description of the edges of a graceful rooted leg,
    indexed by the original absolute difference, with even-depth label
    xs d and odd-depth label ys d. -/
def LegEdgeData (t : Nat) (xs ys : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → d < t →
    xs d < t ∧ ys d < t ∧ gap (xs d) (ys d) = d

def indexedInternalWeight (p t z : Nat) (xs ys : Nat → Nat) (i d : Nat) : Nat :=
  actualWeight p t z i (xs d) (ys d)

theorem leg_labels_distinct {t d : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (hd : 0 < d) (hdt : d < t) :
    xs d ≠ ys d := by
  intro he
  have hh := (hdata d hd hdt).2.2
  rw [he] at hh
  simp [gap] at hh
  omega

theorem indexed_internal_eq {p t z i d : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (hi : i < z) (hd : 0 < d) (hdt : d < t) :
    indexedInternalWeight p t z xs ys i d =
    internalWeight t z (orientIndex z i (xs d) (ys d)) d := by
  obtain ⟨hx, hy, hh⟩ := hdata d hd hdt
  unfold indexedInternalWeight
  rw [actual_weight_eq hi hx hy (leg_labels_distinct hdata hd hdt), hh]

theorem indexed_internal_range {p t z i d : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (hi : i < z) (hd : 0 < d) (hdt : d < t) :
    0 < indexedInternalWeight p t z xs ys i d ∧
    indexedInternalWeight p t z xs ys i d < t * z ∧
    indexedInternalWeight p t z xs ys i d % t ≠ 0 := by
  rw [indexed_internal_eq hdata hi hd hdt]
  exact internal_range (orient_range hi) hd hdt

theorem indexed_internal_surj {p t z v : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (ht : 0 < t) (hv : 0 < v)
    (hu : v < t*z) (hm : v % t ≠ 0) :
    ∃ i d, i < z ∧ 0 < d ∧ d < t ∧ indexedInternalWeight p t z xs ys i d = v := by
  obtain ⟨j,d,hj,hd,hdt,hw⟩ := internal_surj ht hv hu hm
  let i := orientIndex z j (xs d) (ys d)
  have hi : i < z := orient_range hj
  refine ⟨i,d,hi,hd,hdt,?_⟩
  rw [indexed_internal_eq hdata hi hd hdt]
  dsimp [i]
  rw [orient_involution hj, hw]

theorem indexed_internal_injective {p t z i j d e : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (hi : i < z) (hj : j < z)
    (hd : 0 < d) (hdt : d < t) (he : 0 < e) (het : e < t)
    (hw : indexedInternalWeight p t z xs ys i d =
          indexedInternalWeight p t z xs ys j e) :
    i = j ∧ d = e := by
  rw [indexed_internal_eq hdata hi hd hdt, indexed_internal_eq hdata hj he het] at hw
  obtain ⟨hb, hde⟩ := internal_injective (orient_range hi) (orient_range hj) hd hdt he het hw
  subst e
  have hh := congrArg (fun x : Nat => orientIndex z x (xs d) (ys d)) hb
  change orientIndex z (orientIndex z i (xs d) (ys d)) (xs d) (ys d) =
    orientIndex z (orientIndex z j (xs d) (ys d)) (xs d) (ys d) at hh
  rw [orient_involution hi, orient_involution hj] at hh
  exact ⟨hh, rfl⟩

/-- All edge classes after the insertion, indexed by original edge
    differences (old, root-attachment, or an internal edge of a new copy). -/
inductive EdgeIndex where
  | old (d : Nat)
  | root (i : Nat)
  | internal (i d : Nat)
  deriving DecidableEq

def validEdge (b t z : Nat) : EdgeIndex → Prop
  | .old d => 0 < d ∧ d ≤ b
  | .root i => i < z
  | .internal i d => i < z ∧ 0 < d ∧ d < t

/-- Old edges have been shifted; root and internal edges here use the
    actual endpoint formulas, not just an asserted normal form. -/
def edgeValue (p t z a : Nat) (xs ys : Nat → Nat) : EdgeIndex → Nat
  | .old d => d + t*z
  | .root i => gap (newLabel p t i a) (p - 1 - a)
  | .internal i d => indexedInternalWeight p t z xs ys i d

theorem edge_value_range {b p t z a : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (ha : a < p) (hta : a < t)
    {e : EdgeIndex} (he : validEdge b t z e) :
    0 < edgeValue p t z a xs ys e ∧ edgeValue p t z a xs ys e ≤ b + t*z := by
  cases e with
  | old d =>
    simp [validEdge] at he
    simp [edgeValue]
    omega
  | root i =>
    simp [validEdge] at he
    simp only [edgeValue, root_edge ha hta]
    obtain ⟨h₁,h₂,_⟩ := root_weight_range (show 0 < t by omega) he
    omega
  | internal i d =>
    simp only [validEdge] at he
    simp only [edgeValue]
    obtain ⟨h₁,h₂,_⟩ := indexed_internal_range (p := p) hdata he.1 he.2.1 he.2.2
    omega

/-- Exact surjectivity of actual edge classes onto 1,...,b+t*z. -/
theorem edge_value_surj {b p t z a v : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (ha : a < p) (hta : a < t)
    (hv : 0 < v) (hu : v ≤ b + t*z) :
    ∃ e : EdgeIndex, validEdge b t z e ∧ edgeValue p t z a xs ys e = v := by
  by_cases hh : t*z < v
  · obtain ⟨d,hd,hdb,he⟩ := old_edge_surj hh (by omega : v ≤ b + t*z)
    exact ⟨.old d, ⟨hd,hdb⟩, he⟩
  · by_cases hm : v % t = 0
    · obtain ⟨i,hi,he⟩ := root_weight_surj (show 0 < t by omega) hv
        (by omega : v ≤ t*z) hm
      exact ⟨.root i, hi, by simpa [edgeValue, root_edge ha hta] using he⟩
    · have hlt : v < t*z := by
        by_cases he : v = t*z
        · rw [he, Nat.mul_mod_right] at hm
          contradiction
        · omega
      obtain ⟨i,d,hi,hd,hdt,he⟩ := indexed_internal_surj (p := p)
        hdata (show 0 < t by omega) hv hlt hm
      exact ⟨.internal i d, ⟨hi,hd,hdt⟩, he⟩

/-- Exact injectivity of actual edge classes. Together with the previous
    two lemmas this formalizes the entire weight accounting argument. -/
theorem edge_value_injective {b p t z a : Nat} {xs ys : Nat → Nat}
    (hdata : LegEdgeData t xs ys) (ha : a < p) (hta : a < t)
    {e₁ e₂ : EdgeIndex} (h₁ : validEdge b t z e₁) (h₂ : validEdge b t z e₂)
    (he : edgeValue p t z a xs ys e₁ = edgeValue p t z a xs ys e₂) :
    e₁ = e₂ := by
  cases e₁ with
  | old d =>
    simp only [validEdge] at h₁
    cases e₂ with
    | old e =>
      simp only [edgeValue] at he
      have h : d = e := by omega
      rw [h]
    | root j =>
      simp only [validEdge] at h₂
      simp only [edgeValue, root_edge ha hta] at he
      have hr := (root_weight_range (show 0 < t by omega) h₂).2.1
      omega
    | internal j e =>
      simp only [validEdge] at h₂
      simp only [edgeValue] at he
      have hr := (indexed_internal_range (p := p) hdata h₂.1 h₂.2.1 h₂.2.2).2.1
      omega
  | root i =>
    simp only [validEdge] at h₁
    cases e₂ with
    | old e =>
      simp only [validEdge] at h₂
      simp only [edgeValue, root_edge ha hta] at he
      have hr := (root_weight_range (show 0 < t by omega) h₁).2.1
      omega
    | root j =>
      simp only [edgeValue, root_edge ha hta] at he
      have h := root_weight_injective (show 0 < t by omega) he
      rw [h]
    | internal j e =>
      simp only [validEdge] at h₂
      simp only [edgeValue, root_edge ha hta] at he
      have hr := (indexed_internal_range (p := p) hdata h₂.1 h₂.2.1 h₂.2.2).2.2
      have hh := congrArg (fun x : Nat => x % t) he
      change t*(i+1) % t = indexedInternalWeight p t z xs ys j e % t at hh
      rw [Nat.mul_mod_right] at hh
      exact False.elim (hr hh.symm)
  | internal i d =>
    simp only [validEdge] at h₁
    cases e₂ with
    | old e =>
      simp only [validEdge] at h₂
      simp only [edgeValue] at he
      have hr := (indexed_internal_range (p := p) hdata h₁.1 h₁.2.1 h₁.2.2).2.1
      omega
    | root j =>
      simp only [edgeValue, root_edge ha hta] at he
      have hr := (indexed_internal_range (p := p) hdata h₁.1 h₁.2.1 h₁.2.2).2.2
      have hh := congrArg (fun x : Nat => x % t) he
      change indexedInternalWeight p t z xs ys i d % t = t*(j+1) % t at hh
      rw [Nat.mul_mod_right] at hh
      exact False.elim (hr hh)
    | internal j e =>
      simp only [validEdge] at h₂
      simp only [edgeValue] at he
      obtain ⟨hi,hd⟩ := indexed_internal_injective hdata h₁.1 h₂.1
        h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2 he
      rw [hi,hd]

end SpiderArithmetic

#print axioms SpiderArithmetic.newLabel_surj
#print axioms SpiderArithmetic.pair_edge
#print axioms SpiderArithmetic.band_surj
#print axioms SpiderArithmetic.internal_injective
#print axioms SpiderArithmetic.actual_weight_eq
#print axioms SpiderArithmetic.actual_weight_realizes_normalized
#print axioms SpiderArithmetic.full_cover

#print axioms SpiderArithmetic.actual_vertex_surj
#print axioms SpiderArithmetic.actual_vertex_injective
#print axioms SpiderArithmetic.edge_value_surj
#print axioms SpiderArithmetic.edge_value_injective

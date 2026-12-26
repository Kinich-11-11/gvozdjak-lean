module

public import Glue
public import BranchABridge

@[expose] public section


set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Gvozdjak

/-- An alternating rank path on the extremes of [L,L+N). This interface is
temporarily abstracted so the concatenation proof does not depend on the
particular representation of rank words. -/
def OuterExists : Prop :=
  ∀ L N k d : Nat, 0<k → k≤N → 2*d<k → (d=0 ∨ k≠4*d+1) →
  ∃ xs : List Nat,
    xs.Perm (List.range' L ((k+1)/2) ++ List.range' (L+N-k/2) (k/2)) ∧
    (diffs xs).Perm (List.range' (N-k+1) (k-1)) ∧
    xs.head? = some (L+d) ∧
    xs.getLast? = some (L+(if k%2=0 then N-1-((k-1)/2-d) else (k-1)/2-d))

/-- The strong induction hypothesis needed for a strictly shorter residual. -/
def EndpointIH (n : Nat) : Prop :=
  ∀ c : Nat, c<n → ∀ x y : Nat, Admissible c x y → HasEndpoints c x y

/-- A bounded integer admissibility certificate supplies nonnegative labels. -/
theorem int_admiss_bounds {n x y : Int} (h : BranchA.Admiss n x y) :
    1≤n ∧ 0≤x ∧ x<n ∧ 0≤y ∧ y<n := by
  unfold BranchA.Admiss at h
  omega

/-- Direct-prefix assembly from its complete arithmetic certificate.
All statements are actual List.Perm endpoint existence, not numerical tests. -/
theorem assembleDirect (outer : OuterExists) (n a b k : Nat)
    (cert : BranchA.DirectOK n a b k) (ih : EndpointIH n) :
    HasEndpoints n a b := by
  unfold BranchA.DirectOK at cert
  obtain ⟨hkI,hknI,hrI,hrest⟩ := cert
  unfold BranchA.RankOK at hrI
  obtain ⟨_,haI,hakI,hrI⟩ := hrI
  dsimp at hrest
  obtain ⟨hadmI,hgapI,hendI,hlenI⟩ := hrest
  have hk : 0<k := by omega
  have hkn : k<n := by omega
  have hak : 2*a<k := by omega
  have hr : a=0 ∨ k≠4*a+1 := by omega
  let c := n-k
  let L := (k+1)/2
  let x := if k%2=0 then a else c-1-a
  let y := b-L
  let e := if k%2=0 then n-1-((k-1)/2-a) else (k-1)/2-a
  have hc : 0<c := by dsimp [c]; omega
  have hcn : c<n := by dsimp [c]; omega
  have hci : (c:Int)=(n:Int)-(k:Int) := by dsimp [c]; omega
  have hLi : (L:Int)=((k:Int)+1)/2 := by dsimp [L] <;> omega
  have hbounds := int_admiss_bounds hadmI
  have hxi : (x:Int)=(if (k:Int)%2=0 then (a:Int) else (n:Int)-(k:Int)-1-(a:Int)) := by
    by_cases hp : k%2=0
    · have hpi : (k:Int)%2=0 := by omega
      simp [x,hp,hpi]
    · have hpi : (k:Int)%2≠0 := by omega
      simp only [if_neg hp, if_neg hpi] at hbounds ⊢
      dsimp [x]
      rw [if_neg hp]
      omega
  have hyi : (y:Int)=(b:Int)-((k:Int)+1)/2 := by
    dsimp [y,L]
    omega
  have hei : (e:Int)=(if (k:Int)%2=0 then (n:Int)-1-(((k:Int)-1)/2-(a:Int)) else ((k:Int)-1)/2-(a:Int)) := by
    by_cases hp : k%2=0
    · have hpi : (k:Int)%2=0 := by omega
      simp only [e,if_pos hp,if_pos hpi]
      omega
    · have hpi : (k:Int)%2≠0 := by omega
      simp only [e,if_neg hp,if_neg hpi]
      omega
  have haNat : Admissible c x y := by
    apply (BranchA.admissNat_iff c x y).mp
    rwa [hci,hxi,hyi]
  have hb : L+y=b := by omega
  have hn : L+c+k/2=n := by omega
  have hg : gap e (L+x)=c := by
    apply BranchA.gap_of_signed
    rw [Int.natCast_add,hei,hLi,hxi,hci]
    rcases hgapI with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  obtain ⟨P,hPl,hPd,hPh,hPe⟩ := outer 0 n k a hk (by omega) hak hr
  obtain ⟨C,hCl,hCd,hCh,hCe⟩ := translated_path c x y L (ih c hcn x y haNat)
  simp only [Nat.zero_add] at hPl hPh hPe
  change P.getLast?=some e at hPe
  have hPl' : P.Perm (List.range' 0 L ++ List.range' (L+c) (k/2)) := by
    rw [show n-k/2=L+c by omega] at hPl
    exact hPl
  have hPd' : (diffs P).Perm (List.range' (c+1) (k-1)) := hPd
  have hCe' : C.getLast?=some b := by simpa only [hb] using hCe
  apply glue_two n P C _ _ _ _ a e (L+x) b hPl' hCl hPd' hCd hPh hPe hCh hCe'
  · simpa only [hn] using extreme_labels L c (k/2)
  · rw [hg]
    simpa only [show k+c-1=n-1 by omega] using prefix_diffs k c hk hc

/-- Reorder the five disjoint intervals of the A,O,C construction. -/
theorem triple_label_ranges (n Z ell c eta : Nat)
    (hell : ell≤Z) (hc : Z+c=n-Z+eta)
    (hMid : Z+c+(Z-ell-eta)=n-ell)
    (hn : n-ell+ell=n) :
    (((List.range' ell (Z-ell) ++ List.range' (Z+c) (Z-ell-eta)) ++
      (List.range' 0 ell ++ List.range' (n-ell) ell)) ++ List.range' Z c).Perm
      (List.range n) := by
  have p : (((List.range' ell (Z-ell) ++ List.range' (Z+c) (Z-ell-eta)) ++
      (List.range' 0 ell ++ List.range' (n-ell) ell)) ++ List.range' Z c).Perm
      ((((List.range' 0 ell ++ List.range' ell (Z-ell)) ++ List.range' Z c) ++
        List.range' (Z+c) (Z-ell-eta)) ++ List.range' (n-ell) ell) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append]
    omega
  have h1 := ranges_join 0 ell (Z-ell)
  rw [Nat.zero_add, show ell+(Z-ell)=Z by omega] at h1
  have h2 := ranges_join 0 Z c
  rw [Nat.zero_add] at h2
  have h3 := ranges_join 0 (Z+c) (Z-ell-eta)
  rw [Nat.zero_add,hMid] at h3
  have h4 := ranges_join 0 (n-ell) ell
  rw [Nat.zero_add,hn] at h4
  rw [h1,h2,h3,h4] at p
  simpa only [List.range_eq_range'] using p

/-- Reorder the five difference bands, including the two joining edges. -/
theorem triple_diff_ranges (n ell m c : Nat)
    (he : 0<ell) (hm : 0<m) (hc : 0<c)
    (hs : c+m=n-2*ell) (hn : n-2*ell+2*ell=n) :
    ((((List.range' (c+1) (m-1) ++ [c]) ++ List.range' (n-2*ell+1) (2*ell-1)) ++
      [n-2*ell]) ++ List.range' 1 (c-1)).Perm (List.range' 1 (n-1)) := by
  have p : ((((List.range' (c+1) (m-1) ++ [c]) ++ List.range' (n-2*ell+1) (2*ell-1)) ++
      [n-2*ell]) ++ List.range' 1 (c-1)).Perm
      ((((List.range' 1 (c-1) ++ [c]) ++ List.range' (c+1) (m-1)) ++
        [n-2*ell]) ++ List.range' (n-2*ell+1) (2*ell-1)) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append]
    omega
  have h1 : List.range' 1 (c-1) ++ [c]=List.range' 1 c := by
    have q := ranges_join 1 (c-1) 1
    rw [show 1+(c-1)=c by omega,show c-1+1=c by omega] at q
    simpa [List.range'] using q
  have h2 := ranges_join 1 c (m-1)
  rw [show 1+c=c+1 by omega,show c+(m-1)=n-2*ell-1 by omega] at h2
  have h3 : List.range' 1 (n-2*ell-1) ++ [n-2*ell]=List.range' 1 (n-2*ell) := by
    have q := ranges_join 1 (n-2*ell-1) 1
    rw [show 1+(n-2*ell-1)=n-2*ell by omega,show n-2*ell-1+1=n-2*ell by omega] at q
    simpa [List.range'] using q
  have h4 := ranges_join 1 (n-2*ell) (2*ell-1)
  rw [show 1+(n-2*ell)=n-2*ell+1 by omega,show n-2*ell+(2*ell-1)=n-1 by omega] at h4
  rw [h1,h2,h3,h4] at p
  exact p

/-- The outer path can be oriented in either direction without changing
its label or difference multisets. -/
theorem orient_path (xs labs edges : List Nat) (a b : Nat) (firstLow : Bool)
    (hl : xs.Perm labs) (hd : (diffs xs).Perm edges)
    (ha : xs.head?=some a) (hb : xs.getLast?=some b) :
    ∃ y : List Nat, y.Perm labs ∧ (diffs y).Perm edges ∧
      y.head?=some (if firstLow then a else b) ∧
      y.getLast?=some (if firstLow then b else a) := by
  cases firstLow
  · refine ⟨xs.reverse,(List.reverse_perm xs).trans hl,?_,?_,?_⟩
    · rw [diffs_reverse]
      exact (List.reverse_perm (diffs xs)).trans hd
    · simpa [List.head?_reverse] using hb
    · simpa [List.getLast?_reverse] using ha
  · exact ⟨xs,hl,hd,ha,hb⟩

theorem int_cast_bool_ite (b : Bool) (u v : Nat) :
    ((if b then u else v : Nat):Int) = if b then (u:Int) else (v:Int) := by
  cases b <;> rfl

open Lean Elab Tactic Meta in
elab "oma" "[" ids:ident,* "]" : tactic => withMainContext do
  let keep ← ids.getElems.mapM getFVarId
  let mut clearIds := #[]
  for decl in ← getLCtx do
    if !keep.contains decl.fvarId && (← isProp decl.type) then
      clearIds := clearIds.push decl.fvarId
  let g ← (← getMainGoal).tryClearMany clearIds
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

/-- Triple assembly with the arithmetic certificate and shorter residual. -/
theorem assembleTriple (outer : OuterExists) (n a b eta Z ell w x y : Nat)
    (firstLow : Bool) (cert : BranchA.TripleOK n a b eta Z ell w x y firstLow)
    (ih : EndpointIH n) : HasEndpoints n a b := by
  unfold BranchA.TripleOK at cert
  dsimp at cert
  obtain ⟨hellI,hellaI,haZI,hwI,hwellI,hetaI,hcI,hcnI,hmI,hmnI,hrOI,hrAI,hadmI,hgap1I,hgap2I,hendI,hlenI⟩ := cert
  unfold BranchA.RankOK at hrOI hrAI
  obtain ⟨_,_,_,hrOI⟩ := hrOI
  obtain ⟨_,_,hrAkI,hrAI⟩ := hrAI
  let c := n-2*Z+eta
  let m := 2*(Z-ell)-eta
  let Aend := if eta=0 then n-Z+a-ell else ell+Z-1-a
  let Ostart := if firstLow then w else n-ell+w
  let Oend := if firstLow then n-ell+w else w
  have heta : eta=0 ∨ eta=1 := by oma [hetaI]
  have heta_le : eta≤1 := by oma [heta]
  have hell : 0<ell := by oma [hellI]
  have hella : ell≤a := by oma [hellaI]
  have haZ : a<Z := by oma [haZI]
  have hwell : w<ell := by oma [hwellI]
  have hnZ : 2*Z≤n := by oma [hcI,heta_le]
  have hci : (c:Int)=(n:Int)-2*(Z:Int)+(eta:Int) := by oma [hnZ]
  have hmi : (m:Int)=2*((Z:Int)-(ell:Int))-(eta:Int) := by oma [haZ,hella,heta_le]
  have hc : 0<c := by oma [hci,hcI]
  have hcn : c<n := by oma [hci,hcnI]
  have hm : 0<m := by oma [hmi,hmI]
  have hmn : m≤n-2*ell := by oma [hmi,hmnI,hnZ,haZ,hella]
  have hmrank : 2*(a-ell)<m := by oma [hmi,hrAkI,hella]
  have hwRank : 2*w<2*ell := by oma [hwell]
  have hrrO : w=0 ∨ 2*ell≠4*w+1 := by oma [hrOI]
  have hrrA : a-ell=0 ∨ m≠4*(a-ell)+1 := by oma [hrAI,hmi,hella]
  clear hrOI hrAI
  have haNat : Admissible c x y := by
    apply (BranchA.admissNat_iff c x y).mp
    rwa [hci]
  have hb : Z+y=b := by oma [hendI]
  have hmc : c+m=n-2*ell := by oma [hci,hmi,hnZ,hella,haZ]
  have hstartC : Z+c=n-Z+eta := by oma [hci,hnZ]
  have hMid : Z+c+(Z-ell-eta)=n-ell := by oma [hstartC,hella,haZ,heta_le,hnZ]
  have hAendI : (Aend:Int)=
      (if (eta:Int)=0 then (n:Int)-(Z:Int)+(a:Int)-(ell:Int)
        else (ell:Int)+(Z:Int)-1-(a:Int)) := by
    rcases heta with h|h
    · simp [Aend,h]
      oma [h,hella,haZ,hnZ]
    · simp [Aend,h]
      oma [h,hella,haZ,hnZ]
  have hcastNW : ((n-ell+w : Nat):Int)=(n:Int)-(ell:Int)+(w:Int) := by
    oma [hnZ,haZ,hella]
  have hOsI : (Ostart:Int)=
      (if firstLow then (w:Int) else (n:Int)-(ell:Int)+(w:Int)) := by
    unfold Ostart
    rw [int_cast_bool_ite,hcastNW]
  have hOeI : (Oend:Int)=
      (if firstLow then (n:Int)-(ell:Int)+(w:Int) else (w:Int)) := by
    unfold Oend
    rw [int_cast_bool_ite,hcastNW]
  have hgap1 : gap Aend Ostart=c := by
    apply BranchA.gap_of_signed
    rwa [hAendI,hOsI,hci]
  have hgap2 : gap Oend (Z+x)=n-2*ell := by
    apply BranchA.gap_of_signed
    rw [hOeI,Int.natCast_add,show ((n-2*ell : Nat):Int)=(n:Int)-2*(ell:Int) by oma [hnZ,haZ,hella]]
    exact hgap2I
  clear hadmI hgap1I hgap2I
  obtain ⟨A,hAl,hAd,hAh,hAe⟩ := outer ell (n-2*ell) m (a-ell) hm hmn hmrank hrrA
  obtain ⟨rawO,hOl,hOd,hOh,hOe⟩ := outer 0 n (2*ell) w (by oma [hell]) (by oma [hnZ,haZ,hella]) hwRank hrrO
  simp only [Nat.zero_add] at hOl hOh hOe
  have hOl' : rawO.Perm (List.range' 0 ell ++ List.range' (n-ell) ell) := by
    simpa only [show (2*ell+1)/2=ell by oma [],show (2*ell)/2=ell by oma []] using hOl
  have hOe' : rawO.getLast?=some (n-ell+w) := by
    have hlast : (if (2*ell)%2=0 then n-1-((2*ell-1)/2-w) else (2*ell-1)/2-w)=n-ell+w := by
      simp only [if_pos (show (2*ell)%2=0 by oma [])]
      oma [hwell,hell,hnZ,haZ,hella]
    simpa only [hlast] using hOe
  obtain ⟨O,hOl',hOd',hOh',hOe'⟩ := orient_path rawO _ _ w (n-ell+w) firstLow hOl' hOd hOh hOe'
  change O.head?=some Ostart at hOh'
  change O.getLast?=some Oend at hOe'
  have hAl' : A.Perm (List.range' ell (Z-ell) ++ List.range' (Z+c) (Z-ell-eta)) := by
    have f1 : (m+1)/2=Z-ell := by rcases heta with h|h <;> oma [h,hella,haZ,hmi]
    have f2 : m/2=Z-ell-eta := by rcases heta with h|h <;> oma [h,hella,haZ,hmi]
    have f3 : ell+(n-2*ell)-m/2=Z+c := by oma [f2,hstartC,hnZ,haZ,hella,heta_le]
    have f3' : ell+(n-2*ell)-(Z-ell-eta)=Z+c := by rw [←f2]; exact f3
    simpa only [f1,f2,f3'] using hAl
  have hAd' : (diffs A).Perm (List.range' (c+1) (m-1)) := by
    simpa only [show n-2*ell-m+1=c+1 by oma [hmc]] using hAd
  have hAh' : A.head?=some a := by
    simpa only [show ell+(a-ell)=a by oma [hella]] using hAh
  have hAe' : A.getLast?=some Aend := by
    have hend : ell+(if m%2=0 then n-2*ell-1-((m-1)/2-(a-ell)) else (m-1)/2-(a-ell))=Aend := by
      rcases heta with h|h
      · have hp : m%2=0 := by oma [h,hmi]
        simp only [if_pos hp,Aend,if_pos h]
        oma [h,hmi,hella,haZ,hmrank,hnZ]
      · have hp : m%2≠0 := by oma [h,hmi]
        simp only [if_neg hp,Aend,if_neg (show eta≠0 by oma [h])]
        oma [h,hmi,hella,haZ,hmrank,hnZ]
    simpa only [hend] using hAe
  obtain ⟨C,hCl,hCd,hCh,hCe⟩ := translated_path c x y Z (ih c hcn x y haNat)
  refine ⟨(A++O)++C,⟨?_,?_⟩,?_,?_⟩
  · exact ((hAl'.append hOl').append hCl).trans
      (triple_label_ranges n Z ell c eta (by oma [hella,haZ]) hstartC hMid (by oma [hnZ,haZ,hella]))
  · have hAOlast : (A++O).getLast?=some Oend := by simp [List.getLast?_append,hOe']
    rw [diffs_append_seam _ C Oend (Z+x) hAOlast hCh,
      diffs_append_seam A O Aend Ostart hAe' hOh', hgap1,hgap2]
    have hp := ((((hAd'.append (List.Perm.refl [c])).append hOd').append
      (List.Perm.refl [n-2*ell])).append hCd)
    exact hp.trans (triple_diff_ranges n ell m c hell hm hc hmc (by oma [hnZ,haZ,hella]))
  · simp [List.head?_append,hAh']
  · simp [List.getLast?_append,hCe,hb]


/-- Signed branch parameters are nonnegative, permitting direct conversion
from the arithmetic certificate to a natural-number construction. -/
theorem assembleDirectInt (outer : OuterExists) (n a b : Nat) (k : Int)
    (cert : BranchA.DirectOK n a b k) (ih : EndpointIH n) :
    HasEndpoints n a b := by
  have hk : 0≤k := by
    have h := cert.1
    omega
  apply assembleDirect outer n a b k.toNat _ ih
  simpa only [Int.toNat_of_nonneg hk] using cert

theorem assembleTripleInt (outer : OuterExists) (n a b : Nat) (eta Z ell w x y : Int)
    (firstLow : Bool) (cert : BranchA.TripleOK n a b eta Z ell w x y firstLow)
    (ih : EndpointIH n) : HasEndpoints n a b := by
  have h : 0≤eta ∧ 0≤Z ∧ 0≤ell ∧ 0≤w ∧ 0≤x ∧ 0≤y := by
    unfold BranchA.TripleOK at cert
    dsimp at cert
    obtain ⟨hell,hella,haZ,hw,hwell,heta,hc,hcn,hm,hmn,hrO,hrA,hadm,hgap1,hgap2,hend,hlen⟩ := cert
    have hb := int_admiss_bounds hadm
    omega
  obtain ⟨heta,hZ,hell,hw,hx,hy⟩ := h
  apply assembleTriple outer n a b eta.toNat Z.toNat ell.toNat w.toNat x.toNat y.toNat firstLow _ ih
  simpa only [Int.toNat_of_nonneg heta,Int.toNat_of_nonneg hZ,Int.toNat_of_nonneg hell,
    Int.toNat_of_nonneg hw,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] using cert

#print axioms assembleDirectInt
#print axioms assembleTripleInt

#print axioms assembleDirect
#print axioms assembleTriple

end Gvozdjak

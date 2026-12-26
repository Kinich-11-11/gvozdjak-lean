module

public import Glue
public import BranchB
public import RankLists

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Gvozdjak.AssembleB
open Gvozdjak
open BranchB

open Lean Elab Tactic Meta in
/-- Apply the ordinary kernel-producing omega tactic using only named
arithmetic hypotheses, to avoid splitting unrelated branch disjunctions. -/
elab "om" "[" ids:ident,* "]" : tactic => withMainContext do
  let keep ← ids.getElems.mapM getFVarId
  let mut clearIds := #[]
  for decl in ← getLCtx do
    if !keep.contains decl.fvarId && (← isProp decl.type) then
      clearIds := clearIds.push decl.fvarId
  let g ← (← getMainGoal).tryClearMany clearIds
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

/-- Explicit interface for an alternating-rank word on the two extremes of
an interval.  A later theorem will supply this premise. -/
def Outer : Prop :=
  ∀ L U k d : Nat, 1≤k → L≤U → k≤U-L+1 → 2*d<k →
    (d=0 ∨ k≠4*d+1) →
    ∃ xs : List Nat,
      xs.Perm (List.range' L ((k+1)/2) ++ List.range' (U+1-k/2) (k/2)) ∧
      (diffs xs).Perm (List.range' (U+2-L-k) (k-1)) ∧
      xs.head? = some (L+d) ∧
      xs.getLast?=some (if k%2=0 then U-((k-1)/2-d) else L+((k-1)/2-d))

theorem reorderLabels (Alo Ahi C Olo Ohi B : List Nat) :
    (Alo ++ Ahi ++ C ++ Olo ++ Ohi ++ B).Perm
      (Olo ++ Alo ++ (C++B) ++ Ahi ++ Ohi) := by
  let f : Nat → List Nat := fun i =>
    match i with | 0 => Alo | 1 => Ahi | 2 => C | 3 => Olo | 4 => Ohi | _ => B
  have p : ([0,1,2,3,4,5] : List Nat).Perm [3,0,2,5,1,4] := by decide
  simpa [f, List.append_assoc] using (p.map f).flatten

theorem reorderDiffs (A c C cj O o B : List Nat) :
    (A++c++C++cj++O++o++B).Perm (C++c++B++cj++A++o++O) := by
  let f : Nat → List Nat := fun i =>
    match i with | 0 => A | 1 => c | 2 => C | 3 => cj | 4 => O | 5 => o | _ => B
  have p : ([0,1,2,3,4,5,6] : List Nat).Perm [2,1,6,3,0,5,4] := by decide
  simpa [f, List.append_assoc] using (p.map f).flatten

theorem central_one_low (Z c : Nat) :
  (List.range' (Z+1) c ++ [Z]).Perm (List.range' Z (c+1)) := by
  have hp : (List.range' (Z+1) c ++ [Z]).Perm ([Z] ++ List.range' (Z+1) c) :=
    List.perm_append_comm
  have he : [Z] ++ List.range' (Z+1) c = List.range' Z (c+1) := by
    simpa [Nat.add_comm 1 c] using (ranges_join Z 1 c)
  rwa [he] at hp

theorem central_one_high (Z c : Nat) :
  (List.range' Z c ++ [Z+c]).Perm (List.range' Z (c+1)) := by
  rw [← List.range'_1_concat]

theorem central_two_low (Z c : Nat) :
  (List.range' (Z+1) c ++ [Z,Z+c+1]).Perm (List.range' Z (c+2)) := by
  have hp : (List.range' (Z+1) c ++ [Z,Z+c+1]).Perm
      ([Z] ++ List.range' (Z+1) c ++ [Z+c+1]) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁:=List.range' (Z+1) c) (l₂:=[Z])).append_right [Z+c+1]
  have he : [Z] ++ List.range' (Z+1) c = List.range' Z (c+1) := by
    simpa [Nat.add_comm 1 c] using ranges_join Z 1 c
  rw [he] at hp
  have hh : Z+c+1 = Z+(c+1) := by omega
  rwa [hh, ← List.range'_1_concat] at hp

theorem central_two_high (Z c : Nat) :
  (List.range' (Z+1) c ++ [Z+c+1,Z]).Perm (List.range' Z (c+2)) := by
  have h : ([Z+c+1,Z] : List Nat).Perm [Z,Z+c+1] := List.Perm.swap Z (Z+c+1) []
  exact (h.append_left (List.range' (Z+1) c)).trans (central_two_low Z c)

/-- Given the exact partition of the inner residual interval into C and B,
the label blocks from A and O complete the whole range. -/
theorem four_labels (n l Z eta L c j : Nat) (B : List Nat)
    (hl : l+eta≤Z) (hn : 2*Z+c+j=n+eta) (hz : Z≤n)
    (hrest : (List.range' L c ++ B).Perm (List.range' Z (c+j))) :
    (List.range' l (Z-l) ++ List.range' (n-Z+eta) (Z-eta-l) ++
      List.range' L c ++ List.range' 0 l ++ List.range' (n-l) l ++ B).Perm
      (List.range n) := by
  have p := reorderLabels (List.range' l (Z-l)) (List.range' (n-Z+eta) (Z-eta-l))
    (List.range' L c) (List.range' 0 l) (List.range' (n-l) l) B
  have q := ((hrest.append_left (List.range' 0 l ++ List.range' l (Z-l))).append_right
    (List.range' (n-Z+eta) (Z-eta-l))).append_right (List.range' (n-l) l)
  have h1 : List.range' 0 l ++ List.range' l (Z-l) = List.range' 0 Z := by
    simpa only [Nat.zero_add, show l+(Z-l)=Z by omega] using ranges_join 0 l (Z-l)
  have h2 : List.range' 0 Z ++ List.range' Z (c+j) = List.range' 0 (Z+(c+j)) := by
    simpa only [Nat.zero_add] using ranges_join 0 Z (c+j)
  have h3 : List.range' 0 (Z+(c+j)) ++ List.range' (n-Z+eta) (Z-eta-l) =
      List.range' 0 (n-l) := by
    simpa only [Nat.zero_add, show Z+(c+j)=n-Z+eta by omega,
      show n-Z+eta+(Z-eta-l)=n-l by omega] using ranges_join 0 (Z+(c+j)) (Z-eta-l)
  have h4 : List.range' 0 (n-l) ++ List.range' (n-l) l = List.range n := by
    simpa only [Nat.zero_add, show n-l+l=n by omega, List.range_eq_range'] using
      ranges_join 0 (n-l) l
  rw [h1,h2,h3,h4] at q
  rw [h1] at p
  exact p.trans q

/-- The missing differences exactly fill the gaps between the three
alternating/residual path blocks and the final block. -/
theorem four_diffs (c j k o : Nat) (hc : 1≤c) (hj : 1≤j) (hk : 1≤k) (ho : 1≤o) :
    (List.range' (c+j+1) (k-1) ++ [c] ++ List.range' 1 (c-1) ++
      [c+j] ++ List.range' (c+j+k+1) (o-1) ++ [c+j+k] ++
      List.range' (c+1) (j-1)).Perm (List.range' 1 (c+j+k+o-1)) := by
  have p := reorderDiffs (List.range' (c+j+1) (k-1)) [c] (List.range' 1 (c-1))
    [c+j] (List.range' (c+j+k+1) (o-1)) [c+j+k] (List.range' (c+1) (j-1))
  have h1 : List.range' 1 (c-1) ++ [c] = List.range' 1 c := by
    simpa only [show c-1+1=c by omega, show 1+(c-1)=c by omega] using
      (List.range'_1_concat (s:=1) (n:=c-1)).symm
  have h2 : List.range' 1 c ++ List.range' (c+1) (j-1) = List.range' 1 (c+j-1) := by
    simpa only [show 1+c=c+1 by omega, show c+(j-1)=c+j-1 by omega] using ranges_join 1 c (j-1)
  have h3 : List.range' 1 (c+j-1) ++ [c+j] = List.range' 1 (c+j) := by
    simpa only [show c+j-1+1=c+j by omega, show 1+(c+j-1)=c+j by omega] using
      (List.range'_1_concat (s:=1) (n:=c+j-1)).symm
  have h4 : List.range' 1 (c+j) ++ List.range' (c+j+1) (k-1) = List.range' 1 (c+j+k-1) := by
    simpa only [show 1+(c+j)=c+j+1 by omega, show c+j+(k-1)=c+j+k-1 by omega] using ranges_join 1 (c+j) (k-1)
  have h5 : List.range' 1 (c+j+k-1) ++ [c+j+k] = List.range' 1 (c+j+k) := by
    simpa only [show c+j+k-1+1=c+j+k by omega, show 1+(c+j+k-1)=c+j+k by omega] using
      (List.range'_1_concat (s:=1) (n:=c+j+k-1)).symm
  have h6 : List.range' 1 (c+j+k) ++ List.range' (c+j+k+1) (o-1) = List.range' 1 (c+j+k+o-1) := by
    simpa only [show 1+(c+j+k)=c+j+k+1 by omega, show c+j+k+(o-1)=c+j+k+o-1 by omega] using ranges_join 1 (c+j+k) (o-1)
  rwa [h1,h2,h3,h4,h5,h6] at p

/-- Unconditional rank constructor in the shared interface. -/
theorem outer_exists : Outer := by
  intro L U k d hk hLU hm hd hx
  exact GvozRank.wide_rank_path k d L U hd hx hm hLU

/-- Assemble the four actual pieces; only smaller residual instances are
assumed as the induction hypothesis. -/
theorem assemble (outer : Outer) (d : Data) (hd : Checked d)
    (ih : ∀ c : Nat, c < d.n.toNat →
      ∀ x y : Nat, Admissible c x y → HasEndpoints c x y) :
    HasEndpoints d.n.toNat d.a.toNat d.b.toNat := by
  rcases hd with ⟨hparD, hl, hla, haZ, heta0, heta1, hj1, hj2,
    hk, hkn, hkval, hkLow, hkHigh, hArank, hOrank, hw0, hwlt,
    hc1, hcn, hN, hcval, hZL, hLc, hbEnd, hBEnd, hL, hLc',
    hAjoin0, hAjoin1, hjoinsLow, hjoinsHigh, hB1, hB2, hAend0, hAend1,
    hOlow, hOhigh, hres⟩
  rcases hArank with ⟨hAd0,hAdlt,hAdforb⟩
  rcases hOrank with ⟨hOd0,hOdlt,hOdforb⟩
  rcases hres with ⟨hcc, hx0,hxlt,hy0,hylt,hxy,hdiff1,hdiff2,hsum1,hsum2,hrespar⟩
  let n := d.n.toNat
  let a := d.a.toNat
  let b := d.b.toNat
  let l := d.l.toNat
  let Z := d.Z.toNat
  let eta := d.eta.toNat
  let j := d.j.toNat
  let k := d.k.toNat
  let w := d.w.toNat
  let L := d.L.toNat
  let c := d.c.toNat
  let x := d.x.toNat
  let y := d.y.toNat
  let Aend := d.Aend.toNat
  let Ofirst := d.Ofirst.toNat
  let Olast := d.Olast.toNat
  let Bfirst := d.Bfirst.toNat
  have hn0 : 0≤d.n := by om [hc1,hcn]
  have ha0 : 0≤d.a := by om [hl,hla]
  have hZ0 : 0≤d.Z := by om [ha0,haZ]
  have hN2Z : 2*d.Z≤d.n := by om [hcval,hc1,hj1,heta1]
  have hb0 : 0≤d.b := by om [hbEnd,hZ0,hN2Z,heta0,haZ,ha0]
  have hL0 : 0≤d.L := by om [hZ0,hZL]
  have hAendN : 0≤d.Aend := by om [hAend0,hAend1,heta0,heta1,hl,hk,hkn,hAd0,hAdlt]
  have hOfirstN : 0≤d.Ofirst := by om [hBEnd,hOlow,hOhigh,hN2Z,hZ0,hw0,hl,hla,haZ]
  have hOlastN : 0≤d.Olast := by om [hBEnd,hOlow,hOhigh,hN2Z,hZ0,hw0,hl,hla,haZ]
  have hBfirstN : 0≤d.Bfirst := by om [hBEnd,hZ0,hN2Z,heta0,haZ,ha0]
  have hclt : c < n := by dsimp [c,n]; om [hc1,hcn]
  have hcc' : 1<c := by dsimp [c]; om [hc1]
  have hkl : 1≤k := by dsimp [k]; om [hk]
  have hjl : 1≤j := by dsimp [j]; om [hj1,hj2]
  have hll : 1≤l := by dsimp [l]; om [hl]
  have hNnat : n=c+k+2*l+j := by dsimp [n,c,k,l,j]; om [hN,hc1,hk,hl,hj1]
  have hcExact : 2*Z+c+j=n+eta := by dsimp [Z,c,j,n,eta]; om [hcval,hZ0,hn0,hc1,hj1,heta0]
  have hl2 : l+eta≤Z := by dsimp [l,eta,Z]; om [hl,hla,haZ,heta0,heta1,hZ0]
  have hzn : Z≤n := by dsimp [Z,n]; om [hN2Z,hZ0]
  have hAdmiss : Admissible c x y := by
    right
    unfold gap
    dsimp [c,x,y]
    repeat' apply And.intro
    all_goals om [hc1,hx0,hxlt,hy0,hylt,hxy,hdiff1,hdiff2,hsum1,hsum2,hrespar]
  have hC := ih c hclt x y hAdmiss
  obtain ⟨C,pC,eC,hCfirst,hClast⟩ := translated_path c x y L hC
  -- Construct the initial alternating segment A.
  have hLU : l≤n-1-l := by dsimp [l,n]; om [hl,hk,hkn]
  have hkm : k≤n-1-l-l+1 := by dsimp [k,n,l]; om [hl,hk,hkn]
  have hka : 2*(a-l)<k := by dsimp [a,l,k]; om [ha0,hl,hla,hk,hAdlt,hAdforb]
  have hka' : a-l=0 ∨ k≠4*(a-l)+1 := by dsimp [a,l,k]; om [ha0,hl,hla,hk,hAdlt,hAdforb]
  obtain ⟨A,pA0,eA0,hAfirst0,hAlast0⟩ :=
    outer l (n-1-l) k (a-l) hkl hLU hkm hka hka'
  have pA : A.Perm (List.range' l (Z-l) ++ List.range' (n-Z+eta) (Z-eta-l)) := by
    have hlA : (k+1)/2=Z-l := by dsimp [k,Z,l]; om [hk,hkLow,hZ0,hl,hla,haZ]
    have hhA : k/2=Z-eta-l := by dsimp [k,Z,eta,l]; om [hk,hkHigh,hZ0,heta0,hl,hla,haZ,heta1]
    have hsA : n-1-l+1-k/2=n-Z+eta := by dsimp [n,l,k,Z,eta]; om [hkHigh,hl,hk,hkn,hZ0,heta0,heta1,hla,haZ,hN2Z]
    rw [hsA,hlA,hhA] at pA0
    exact pA0
  have eA : (diffs A).Perm (List.range' (c+j+1) (k-1)) := by
    have heA : n-1-l+2-l-k=c+j+1 := by om [hNnat,hcc',hkl,hjl]
    simpa only [heA] using eA0
  have hAfirst : A.head?=some a := by
    have hf : l+(a-l)=a := by dsimp [l,a]; om [hl,hla]
    simpa only [hf] using hAfirst0
  have hAlast : A.getLast?=some Aend := by
    by_cases hp : d.eta=0
    · have hh := hAend0 hp
      have hp' : k%2=0 := by dsimp [k]; om [hk,hh]
      have hval : n-1-l-((k-1)/2-(a-l))=Aend := by dsimp [n,l,k,a,Aend]; om [hh,hAendN,hl,hk,hkn,hla,hAdlt,hAd0]
      simpa only [hp',if_true,hval] using hAlast0
    · have hp1 : d.eta=1 := by om [hp,heta0,heta1]
      have hh := hAend1 hp1
      have hp' : ¬k%2=0 := by dsimp [k]; om [hk,hh]
      have hval : l+((k-1)/2-(a-l))=Aend := by dsimp [n,l,k,a,Aend]; om [hh,hAendN,hl,hk,hkn,hla,hAdlt,hAd0]
      simpa only [hp',if_false,hval] using hAlast0
  -- Construct the outer segment O, reversing it when required.
  have hOm : 2*l≤n-1-0+1 := by om [hNnat,hcc',hkl,hjl]
  have hOw : 2*w<2*l := by dsimp [w,l]; om [hw0,hwlt,hl,hOdforb]
  have hOw' : w=0 ∨ 2*l≠4*w+1 := by dsimp [w,l]; om [hw0,hwlt,hl,hOdforb]
  obtain ⟨O0,pO0,eO0,hOfirst0,hOlast0⟩ :=
    outer 0 (n-1) (2*l) w (by om [hll]) (by om []) hOm hOw hOw'
  have pOstart : O0.Perm (List.range' 0 l ++ List.range' (n-l) l) := by
    simpa only [show (2*l+1)/2=l by om [],show 2*l/2=l by om [],show n-1+1-l=n-l by om [hNnat,hcc',hkl,hjl]] using pO0
  have eOstart : (diffs O0).Perm (List.range' (c+j+k+1) (2*l-1)) := by
    simpa only [show n-1+2-0-2*l=c+j+k+1 by om [hNnat,hcc',hkl,hjl]] using eO0
  have hOfirstStart : O0.head?=some w := by simpa only [Nat.zero_add] using hOfirst0
  have hOlastStart : O0.getLast?=some (n-l+w) := by
    have hlast : n-1-((2*l-1)/2-w)=n-l+w := by om [hOw,hll,hNnat,hcc',hkl,hjl]
    simpa only [show (2*l)%2=0 by om [],if_true,hlast] using hOlast0
  have existsO : ∃ O : List Nat,
      O.Perm (List.range' 0 l ++ List.range' (n-l) l) ∧
      (diffs O).Perm (List.range' (c+j+k+1) (2*l-1)) ∧
      O.head?=some Ofirst ∧ O.getLast?=some Olast := by
    rcases hBEnd with hbL|hbR
    · have hh := hOlow hbL
      have hh1 : Ofirst=w := by dsimp [Ofirst,w]; om [hh,hw0,hOfirstN]
      have hh2 : Olast=n-l+w := by dsimp [Olast,n,l,w]; om [hh,hN2Z,hl,hla,haZ,hw0,hOlastN]
      exact ⟨O0,pOstart,eOstart,by rw [hh1]; exact hOfirstStart,by rw [hh2]; exact hOlastStart⟩
    · have hh := hOhigh hbR
      have hh1 : Olast=w := by dsimp [Olast,w]; om [hh,hw0,hOlastN]
      have hh2 : Ofirst=n-l+w := by dsimp [Ofirst,n,l,w]; om [hh,hN2Z,hl,hla,haZ,hw0,hOfirstN]
      refine ⟨O0.reverse,(List.reverse_perm _).trans pOstart,?_,?_,?_⟩
      · rw [diffs_reverse]; exact (List.reverse_perm _).trans eOstart
      · rw [List.head?_reverse,hh2]; exact hOlastStart
      · rw [List.getLast?_reverse,hh1]; exact hOfirstStart
  obtain ⟨O,pO,eO,hOfirst,hOlast⟩ := existsO
  -- Build B together with its exact interval and difference certificates.
  have existsB : ∃ B : List Nat,
      (List.range' L c ++ B).Perm (List.range' Z (c+j)) ∧
      (diffs B).Perm (List.range' (c+1) (j-1)) ∧
      B.head?=some Bfirst ∧ B.getLast?=some b := by
    by_cases hj : d.j=1
    · have hh := hB1 hj
      have hj' : j=1 := by dsimp [j]; om [hj]
      have hf : Bfirst=b := by dsimp [Bfirst,b]; om [hh,hBfirstN,hb0]
      refine ⟨[b],?_,?_,by simp [hf],rfl⟩
      · rcases hh.2 with hhL|hhR
        · have hLnat : L=Z+1 := by dsimp [L,Z]; om [hhL,hL0,hZ0]
          have hBnat : b=Z := by dsimp [b,Z]; om [hhL,hb0,hZ0]
          simpa only [hLnat,hBnat,hj'] using central_one_low Z c
        · have hLnat : L=Z := by dsimp [L,Z]; om [hhR,hL0,hZ0]
          have hBnat : b=Z+c := by dsimp [b,Z,c]; om [hhR,hb0,hZ0,hc1,hcval,hj]
          simpa only [hLnat,hBnat,hj'] using central_one_high Z c
      · rw [hj']; simp [diffs]
    · have hj' : d.j=2 := by om [hj,hj1,hj2]
      have hJnat : j=2 := by dsimp [j]; om [hj']
      have hh := hB2 hj'
      have hLnat : L=Z+1 := by dsimp [L,Z]; om [hh,hL0,hZ0]
      have hgap : gap Bfirst b=c+1 := by unfold gap; dsimp [Bfirst,b,c]; om [hh,hBfirstN,hb0,hc1]
      refine ⟨[Bfirst,b],?_,?_,rfl,rfl⟩
      · rcases hh.2.2.2 with hhL|hhR
        · have hB1nat : Bfirst=Z := by dsimp [Bfirst,Z]; om [hhL,hBfirstN,hZ0]
          have hB2nat : b=Z+c+1 := by dsimp [b,Z,c]; om [hhL,hb0,hZ0,hc1,hcval,hj']
          simpa only [hLnat,hB1nat,hB2nat,hJnat] using central_two_low Z c
        · have hB1nat : Bfirst=Z+c+1 := by dsimp [Bfirst,Z,c]; om [hh,hhR,hBfirstN,hZ0,hc1,hcval]
          have hB2nat : b=Z := by dsimp [b,Z]; om [hhR,hb0,hZ0]
          simpa only [hLnat,hB1nat,hB2nat,hJnat] using central_two_high Z c
      · rw [hJnat]; simp [diffs,hgap]
  obtain ⟨B,pB,eB,hBfirst,hBlast⟩ := existsB
  have hseam1 : gap Aend (L+x)=c := by
    unfold gap
    dsimp [Aend,L,x,c]
    om [hAjoin0,hAjoin1,hAendN,hL0,hx0,hc1,heta0,heta1]
  have hseam2 : gap (L+y) Ofirst=c+j := by
    unfold gap
    dsimp [L,y,Ofirst,c,j]
    om [hBEnd,hjoinsLow,hjoinsHigh,hL0,hy0,hOfirstN,hc1,hj1]
  have hseam3 : gap Olast Bfirst=c+j+k := by
    unfold gap
    dsimp [Olast,Bfirst,c,j,k]
    om [hBEnd,hjoinsLow,hjoinsHigh,hOlastN,hBfirstN,hc1,hj1,hk,hN]
  have hlabels := four_labels n l Z eta L c j B hl2 hcExact hzn pB
  have hdif := four_diffs c j k (2*l) (by om [hcc']) hjl hkl (by om [hll])
  have hCObegin : (C++(O++B)).head? = some (L+x) := by simp [List.head?_append,hCfirst]
  have hOBbegin : (O++B).head? = some Ofirst := by simp [List.head?_append,hOfirst]
  refine ⟨A++(C++(O++B)), ⟨?_,?_⟩,?_,?_⟩
  · have hp := pA.append (pC.append (pO.append (List.Perm.refl B)))
    apply hp.trans
    simpa only [List.append_assoc] using hlabels
  · rw [diffs_append_seam A (C++(O++B)) Aend (L+x) hAlast hCObegin,
      diffs_append_seam C (O++B) (L+y) Ofirst hClast hOBbegin,
      diffs_append_seam O B Olast Bfirst hOlast hBfirst,hseam1,hseam2,hseam3]
    have hperm := eA.append ((List.Perm.refl [c]).append (eC.append
      ((List.Perm.refl [c+j]).append (eO.append ((List.Perm.refl [c+j+k]).append eB)))))
    simp only [List.append_assoc]
    apply hperm.trans
    simpa only [List.append_assoc,show c+j+k+2*l-1=n-1 by om [hNnat]] using hdif
  · change (A++(C++(O++B))).head?=some a
    simp [List.head?_append,hAfirst]
  · change (A++(C++(O++B))).getLast?=some b
    simp [List.getLast?_append,hBlast]

/-- Unconditional assembly step after importing the verified rank lemma. -/
theorem assemble_checked (d : Data) (hd : Checked d)
    (ih : ∀ c : Nat, c < d.n.toNat →
      ∀ x y : Nat, Admissible c x y → HasEndpoints c x y) :
    HasEndpoints d.n.toNat d.a.toNat d.b.toNat :=
  assemble outer_exists d hd ih

#print axioms four_labels
#print axioms four_diffs
#print axioms assemble_checked

end Gvozdjak.AssembleB

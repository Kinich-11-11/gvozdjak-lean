module

public import Seeds
public import Glue
public import BranchABridge
public import BranchB

@[expose] public section


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Gvozdjak

/-- Existence of an arithmetically certified direct prefix. -/
def DirectCase (n a b : Int) : Prop :=
  ∃ k : Int, _root_.BranchA.DirectOK n a b k

/-- Existence of an arithmetically certified triple A,O,C. -/
def TripleCase (n a b : Int) : Prop :=
  ∃ (eta Z ell w x y : Int) (firstLow : Bool),
    _root_.BranchA.TripleOK n a b eta Z ell w x y firstLow

/-- Existence of an arithmetically certified four-segment row, including
    the actual underlying parameter data used to compute it. -/
def FourCase (n a b : Int) : Prop :=
  ∃ (high firstLow : Bool) (h s r e D eta shift j : Int),
    let d := BranchB.mkData high firstLow h s r e D eta shift j
    d.n = n ∧ d.a = a ∧ d.b = b ∧ BranchB.Checked d

def CertifiedCase (n a b : Int) : Prop :=
  DirectCase n a b ∨ TripleCase n a b ∨ FourCase n a b

/-- The branches for a normalized low endpoint, tested in the specified
    order: direct first, then generic triple, then L3, L2, or L1. -/
theorem lowCases (h s r e : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 1≤r)
    (he : e=0 ∨ e=1) (hs0 : e=0 → 1≤s)
    (hn : 21≤4*h+4*s+2*r+e) :
    CertifiedCase (4*h+4*s+2*r+e) (2*h+s) (2*h+s+r) := by
  unfold CertifiedCase
  by_cases hdirect : h<r
  · left
    obtain p | p := _root_.BranchA.lowDirect h s r e hh hs hdirect he hs0 hn
    · exact ⟨_,p⟩
    · exact ⟨_,p⟩
  · have hhr : r≤h := by omega
    right
    by_cases htriple : s+e≤h
    · left
      exact ⟨_,_,_,_,_,_,false,
        _root_.BranchA.genericLow h s r e hh hs hr hhr he hs0 htriple hn⟩
    · right
      have hbound := _root_.BranchA.remainingLow h s e htriple
      have p : BranchB.lowParameters h s r e := by
        unfold BranchB.lowParameters BranchB.order
        exact ⟨hh,hs,hr,hhr,hbound,by omega,by omega,hs0,hn⟩
      by_cases l3 : h=s ∧ s=r
      · exact ⟨false,false,h,s,r,e,0,1,0,2,
          rfl,rfl,rfl, (BranchB.L3_checked h s r e p l3.1 l3.2).1⟩
      · by_cases l2 : 2*h=s+e-1
        · exact ⟨false,false,h,s,r,e,BranchB.DL2 (BranchB.zlabel h s r) r,0,0,2,
            rfl,rfl,rfl,(BranchB.L2_checked h s r e p l3 l2).1⟩
        · exact ⟨false,true,h,s,r,e,BranchB.defaultD (BranchB.zlabel h s r),0,0,1,
            rfl,rfl,rfl,(BranchB.L1_checked h s r e p l3 l2).1⟩

/-- The branches for a normalized high endpoint, tested in the specified
    order: direct, boundary triple T1, generic triple T0, then H1, H3, H2. -/
theorem highCases (h s r e : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 0≤r)
    (he : e=1 ∨ e=2) (hs1 : e=1 → 1≤s)
    (hn : 21≤4*h+4*s+2*r+e) :
    CertifiedCase (4*h+4*s+2*r+e) (2*h+s)
      (4*h+4*s+2*r+e-1-(2*h+s+r)) := by
  unfold CertifiedCase
  by_cases hdirect : h<r
  · left
    obtain p | p | p := _root_.BranchA.highDirect h s r e hh hs hdirect he hs1 hn
    · exact ⟨_,p⟩
    · exact ⟨_,p⟩
    · exact ⟨_,p⟩
  · have hhr : r≤h := by omega
    right
    by_cases hboundary : h=s+e-1 ∨ (r=0 ∧ s+e-1≤h)
    · left
      exact ⟨_,_,_,_,_,_,true,
        _root_.BranchA.highBoundary h s r e hh hs hr hhr he hs1 hboundary hn⟩
    · by_cases htriple : s+e≤h
      · left
        exact ⟨_,_,_,_,_,_,false,
          _root_.BranchA.genericHigh h s r e hh hs hr hhr he hs1 htriple hboundary hn⟩
      · right
        have hbound := _root_.BranchA.remainingHigh h s r e hboundary htriple
        have p : BranchB.highParameters h s r e := by
          unfold BranchB.highParameters BranchB.order
          exact ⟨hh,hs,hr,hhr,hbound,by omega,by omega,hs1,hn⟩
        by_cases h1 : 1≤r
        · exact ⟨true,false,h,s,r,e,BranchB.DH1 (BranchB.zlabel h s r) r,0,0,1,
            rfl,rfl,rfl,(BranchB.H1_checked h s r e p h1).1⟩
        · have hr0 : r=0 := by omega
          by_cases h3 : 2*h=s+e-2
          · exact ⟨true,true,h,s,r,e,BranchB.DH3 (BranchB.zlabel h s r),1,1,2,
              rfl,rfl,rfl,(BranchB.H3_checked h s r e p hr0 h3).1⟩
          · exact ⟨true,false,h,s,r,e,BranchB.defaultD (BranchB.zlabel h s r),1,1,1,
              rfl,rfl,rfl,(BranchB.H2_checked h s r e p hr0 h3).1⟩

/-- Every normalized input outside the finite base has one of the three
    kinds of certified decompositions.  This is a purely arithmetical,
    unbounded result, without any assumption about the constructors. -/
theorem normalized_certified_cases (n a b : Int)
    (hn : 21≤n) (hab : a<b) (hsum : a+b≤n-1)
    (hadm : _root_.BranchA.Admiss n a b) : CertifiedCase n a b := by
  by_cases hlow : 2*b≤n-1
  · let q := n/2
    let h := (a+b-q)/2
    let s := q-b
    let r := b-a
    let e := n-2*q
    have p := _root_.BranchA.lowParameters n a b hadm hab hsum hlow
    change _root_.BranchA.LowParams n a b h s r e at p
    rcases p with ⟨hh,hs,hr,he,hs0,hnEq,haEq,hbEq,_⟩
    have hc := lowCases h s r e hh hs hr he hs0 (by omega)
    rw [← hnEq,← haEq] at hc
    have hb' : a+r=b := by omega
    rw [hb'] at hc
    exact hc
  · let q := n/2
    let z := n-1-b
    let lam := n-1-q
    let h := (a+z-lam)/2
    let s := lam-z
    let r := z-a
    let e := n-2*lam
    have p := _root_.BranchA.highParameters n a b hadm hab hsum (by omega)
    change _root_.BranchA.HighParams n a b h s r e at p
    rcases p with ⟨hh,hs,hr,he,hs1,hnEq,haEq,hbEq,_⟩
    have hc := highCases h s r e hh hs hr he hs1 (by omega)
    have hb' : n-1-(2*h+s+r)=b := by omega
    rw [← hnEq,← haEq] at hc
    -- After rewriting a, the endpoint expression uses a rather than 2*h+s.
    have hb'' : n-1-(a+r)=b := by omega
    rw [hb''] at hc
    exact hc

/-- The strong induction hypothesis needed by every assembler. -/
def SmallerEndpoints (n : Nat) : Prop :=
  ∀ c : Nat, c<n → ∀ x y : Nat, Admissible c x y → HasEndpoints c x y

/-- Exact interfaces for consuming the arithmetic decomposition
    certificates to assemble genuine graceful lists. -/
def DirectAssembly : Prop :=
  ∀ (n a b : Nat) (k : Int),
    _root_.BranchA.DirectOK (n:Int) (a:Int) (b:Int) k →
    SmallerEndpoints n → HasEndpoints n a b

def TripleAssembly : Prop :=
  ∀ (n a b : Nat) (eta Z ell w x y : Int) (firstLow : Bool),
    _root_.BranchA.TripleOK (n:Int) (a:Int) (b:Int) eta Z ell w x y firstLow →
    SmallerEndpoints n → HasEndpoints n a b

def FourAssembly : Prop :=
  ∀ (n a b : Nat) (high firstLow : Bool) (h s r e D eta shift j : Int),
    let d := BranchB.mkData high firstLow h s r e D eta shift j
    d.n = (n:Int) → d.a = (a:Int) → d.b = (b:Int) →
      BranchB.Checked d → SmallerEndpoints n → HasEndpoints n a b

/-- Strong induction, normalization, and exhaustive branch selection.
    The three list-assembly statements are explicit theorem hypotheses,
    not assumed axioms.  Substituting their constructive proofs yields
    the desired unconditional sufficiency theorem. -/
theorem endpoint_sufficiency_from_assemblies
    (hDirect : DirectAssembly) (hTriple : TripleAssembly) (hFour : FourAssembly)
    (n a b : Nat) (h : Admissible n a b) : HasEndpoints n a b := by
  revert a b
  refine Nat.strongRecOn (motive := fun n => ∀ a b : Nat,
    Admissible n a b → HasEndpoints n a b) n ?_
  intro n ih a b h
  by_cases hn : n≤20
  · exact finite_base n a b hn h
  · apply normalize_endpoint_problem n (by omega) ?_ a b h
    intro a b hab hsum hadm
    have hh : _root_.BranchA.Admiss (n:Int) (a:Int) (b:Int) :=
      (_root_.BranchA.admissNat_iff n a b).mpr hadm
    have hc := normalized_certified_cases (n:Int) (a:Int) (b:Int)
      (by omega) (by omega) (by omega) hh
    rcases hc with hc | hc | hc
    · obtain ⟨k,hk⟩ := hc
      exact hDirect n a b k hk ih
    · obtain ⟨eta,Z,ell,w,x,y,firstLow,hcheck⟩ := hc
      exact hTriple n a b eta Z ell w x y firstLow hcheck ih
    · obtain ⟨high,firstLow,h,s,r,e,D,eta,shift,j,hn,ha,hb,hcheck⟩ := hc
      exact hFour n a b high firstLow h s r e D eta shift j hn ha hb hcheck ih

#print axioms normalized_certified_cases
#print axioms endpoint_sufficiency_from_assemblies

end Gvozdjak

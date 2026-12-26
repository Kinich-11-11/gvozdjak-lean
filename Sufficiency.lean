module

public import Induction
public import AssembleA
public import AssembleB
public import Outer
public import Necessity

@[expose] public section


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Gvozdjak

theorem direct_assembly_complete : DirectAssembly := by
  intro n a b k h ih
  exact assembleDirectInt outer_exists n a b k h ih

theorem triple_assembly_complete : TripleAssembly := by
  intro n a b eta Z ell w x y firstLow h ih
  exact assembleTripleInt outer_exists n a b eta Z ell w x y firstLow h ih

theorem four_assembly_complete : FourAssembly := by
  intro n a b high firstLow h s r e D eta shift j
  let d := BranchB.mkData high firstLow h s r e D eta shift j
  change d.n = (n:Int) → d.a = (a:Int) → d.b = (b:Int) →
      BranchB.Checked d → SmallerEndpoints n → HasEndpoints n a b
  intro hn ha hb hcheck ih
  have hn' : d.n.toNat = n := by omega
  have ha' : d.a.toNat = a := by omega
  have hb' : d.b.toNat = b := by omega
  have hp := AssembleB.assemble_checked d hcheck
    (by simpa only [hn', SmallerEndpoints] using ih)
  simpa only [hn',ha',hb'] using hp

/-- Gvozdjak's prescribed-endpoint conjecture, sufficiency direction.
    The proof has no external certificate assumptions. -/
theorem endpoint_sufficiency (n a b : Nat) (h : Admissible n a b) :
    HasEndpoints n a b :=
  endpoint_sufficiency_from_assemblies
    direct_assembly_complete triple_assembly_complete four_assembly_complete n a b h

/-- Full endpoint classification (including the singleton case). -/
theorem endpoint_classification (n a b : Nat) :
    HasEndpoints n a b ↔ Admissible n a b :=
  ⟨endpoint_necessity n a b, endpoint_sufficiency n a b⟩

#print axioms endpoint_classification
#print axioms direct_assembly_complete
#print axioms triple_assembly_complete
#print axioms four_assembly_complete
#print axioms endpoint_sufficiency

end Gvozdjak

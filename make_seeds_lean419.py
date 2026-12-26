"""Generate an explicit Lean certificate from the finite seed data.

Lean's kernel checks the resulting theorems via decide, not this Python script.
Usage: python3 make_seeds.py /path/to/seeds.txt > Seeds.lean
"""
import pathlib,sys
words = pathlib.Path(sys.argv[1]).read_text().split()
alphabet = "0123456789abcdefghij"
rows = {n: {} for n in range(1,21)}
for word in words:
    w = tuple(alphabet.index(c) for c in word)
    n = len(w)
    v = tuple(n-1-x for x in w)
    for t in (w, w[::-1], v, v[::-1]):
        rows[n][t[0],t[-1]] = t

print(r"""import Core

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Gvozdjak

/-
Explicit finite certificate, constructed by reversal and complementation
of 206 witness words. The generator is not a trusted proof: every closed
statement about a candidate word and every bounded endpoint pair below
is checked by Lean's kernel using ordinary `decide`.
-/
local instance (n a b : Nat) : Decidable (Admissible n a b) := by
  unfold Admissible
  infer_instance

local instance (n : Nat) (xs : List Nat) : Decidable (Graceful n xs) := by
  unfold Graceful
  infer_instance
""")

for n,d in rows.items():
    print(f"/-- Explicit witnesses of order {n}; {len(d)} ordered endpoints. -/")
    print(f"def seed{n} (a b : Nat) : List Nat :=")
    print("  match a, b with")
    for (a,b), w in sorted(d.items()):
        print(f"  | {a}, {b} => [" + ", ".join(map(str,w)) + "]")
    print("  | _, _ => []")
    print()
    print(f"theorem seed{n}_correct : ∀ a b : Fin {n},")
    print(f"    Admissible {n} a.val b.val →")
    print(f"    Graceful {n} (seed{n} a.val b.val) ∧")
    print(f"    (seed{n} a.val b.val).head? = some a.val ∧")
    print(f"    (seed{n} a.val b.val).getLast? = some b.val := by")
    print("  decide")
    print()

print("def seed (n a b : Nat) : List Nat :=")
print("  match n with")
for n in rows:
    print(f"  | {n} => seed{n} a b")
print("  | _ => []")
print()
print(r"""theorem seed_correct (n : Nat) (hn : n ≤ 20) (a b : Fin n)
    (h : Admissible n a.val b.val) :
    Graceful n (seed n a.val b.val) ∧
    (seed n a.val b.val).head? = some a.val ∧
    (seed n a.val b.val).getLast? = some b.val := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
      n = 20 := by omega
  rcases hc with hz | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 |
    h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20
  · subst n
    exact a.elim0""")

for n in rows:
    print(f"  · subst n\n    exact seed{n}_correct a b h")

print(r"""
/-- The complete finite induction base, with no hypotheses beyond
    the required endpoint criterion and the order bound. -/
theorem finite_base (n a b : Nat) (hn : n ≤ 20) (h : Admissible n a b) :
    HasEndpoints n a b := by
  have ha : a < n := by
    rcases h with ⟨h1, h2, _⟩ | ⟨_, h1, _⟩
    · omega
    · exact h1
  have hb : b < n := by
    rcases h with ⟨h1, _, h2⟩ | ⟨_, _, h1, _⟩
    · omega
    · exact h1
  let i : Fin n := ⟨a, ha⟩
  let j : Fin n := ⟨b, hb⟩
  exact ⟨seed n a b, seed_correct n hn i j h⟩

#print axioms finite_base
end Gvozdjak
""")

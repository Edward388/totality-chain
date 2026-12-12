/-
  bsd/IntDivMod.lean — T39 (goal G289e-5, piece b): integer division with a natural remainder, without the core `%`
  lemmas (lib/ModN: md, dv, spec, md_lt):
    neg_succ     negSucc n = −(n + 1),
    int_divmod   0 < p ⇒ every integer X = p·q + r with r a natural number < p.
  Lean 4 core plus lib/ModN, lib/Gcd (le_dest, le_add'), lib/IntRing (lib_int).
-/
import lib.ModN
import lib.Gcd

namespace IntDivMod
open LibGcd LibInt

theorem neg_succ (n : Nat) : Int.negSucc n = -(Int.ofNat n + 1) := rfl

/-- **X = p·q + r, 0 ≤ r < p** -/
theorem int_divmod (p : Nat) (hp : 0 < p) :
    ∀ X : Int, ∃ q : Int, ∃ r : Nat, r < p ∧ X = Int.ofNat p * q + Int.ofNat r
  | Int.ofNat n => ⟨Int.ofNat (LibMod.dv p n), LibMod.md p n, LibMod.md_lt hp n,
      (congrArg Int.ofNat (LibMod.spec p n)).trans rfl⟩
  | Int.negSucc n => by
    have hlt : LibMod.md p n + 1 ≤ p := LibMod.md_lt hp n
    obtain ⟨r', hr'⟩ := le_dest hlt
    refine ⟨-(Int.ofNat (LibMod.dv p n) + 1), r', ?_, ?_⟩
    · show r' + 1 ≤ p
      have h := le_add' (r' + 1) (LibMod.md p n)
      rw [hr', show LibMod.md p n + 1 + r' = r' + 1 + LibMod.md p n by lib_nat]
      exact h
    · have hn : Int.ofNat n = Int.ofNat p * Int.ofNat (LibMod.dv p n) + Int.ofNat (LibMod.md p n) :=
        (congrArg Int.ofNat (LibMod.spec p n)).trans rfl
      have hp' : Int.ofNat p = Int.ofNat (LibMod.md p n) + 1 + Int.ofNat r' := (congrArg Int.ofNat hr').trans rfl
      rw [neg_succ, hn, hp']
      lib_int

end IntDivMod

#print axioms IntDivMod.neg_succ
#print axioms IntDivMod.int_divmod

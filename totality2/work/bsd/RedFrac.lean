/-
  bsd/RedFrac.lean — T39 goal G906a4-3d2d (integer model): every fraction W/Q (Q > 0) has a lowest-terms form,
  W = g·p, Q = g·q, g, q > 0, a·q + b·p = 1 (Bézout witness), from lib/Gcd.bezout on the absolute value.
    red_nat   natural numerator
    red_int   integer numerator (sign carried by p)
  Lean 4 core plus lib/Gcd, bsd/CopReduce (int_cancel).
-/
import lib.Gcd
import bsd.CopReduce

namespace RedFrac
open LibGcd LibInt

theorem red_nat (w Q : Nat) (hQ : 0 < Q) :
    ∃ g p q : Nat, 0 < g ∧ w = g * p ∧ Q = g * q ∧ 0 < q ∧
      ∃ a b : Int, a * Int.ofNat q + b * Int.ofNat p = 1 := by
  obtain ⟨g, gQ, gw, _, a, b, hab⟩ := bezout Q w
  obtain ⟨q, hq⟩ := gQ
  obtain ⟨p, hp⟩ := gw
  cases g with
  | zero =>
    have h0 : Q = 0 := by rw [hq]; exact FTAChain.nzero_mul q
    rw [h0] at hQ; exact absurd hQ (Nat.lt_irrefl 0)
  | succ k =>
    cases q with
    | zero =>
      have h0 : Q = 0 := by rw [hq]; rfl
      rw [h0] at hQ; exact absurd hQ (Nat.lt_irrefl 0)
    | succ j =>
      refine ⟨k + 1, p, j + 1, Nat.succ_pos k, hp, hq, Nat.succ_pos j, a, b, ?_⟩
      have hne : Int.ofNat (k + 1) ≠ 0 := fun e => Int.noConfusion e (fun e' => Nat.noConfusion e')
      apply CopReduce.int_cancel hne
      have e1 : Int.ofNat (k + 1) * (a * Int.ofNat (j + 1) + b * Int.ofNat p)
          = a * Int.ofNat ((k + 1) * (j + 1)) + b * Int.ofNat ((k + 1) * p) := by
        show Int.ofNat (k + 1) * (a * Int.ofNat (j + 1) + b * Int.ofNat p)
          = a * (Int.ofNat (k + 1) * Int.ofNat (j + 1)) + b * (Int.ofNat (k + 1) * Int.ofNat p)
        lib_int
      rw [e1, ← hq, ← hp, hab]
      lib_int

theorem red_int (W : Int) (Q : Nat) (hQ : 0 < Q) :
    ∃ g p q, 0 < g ∧ W = Int.ofNat g * p ∧ Q = g * q ∧ 0 < q ∧ ∃ a b : Int, a * Int.ofNat q + b * p = 1 := by
  cases W with
  | ofNat w =>
    obtain ⟨g, p, q, hg, hp, hq, hq0, a, b, hab⟩ := red_nat w Q hQ
    exact ⟨g, Int.ofNat p, q, hg, by rw [hp]; rfl, hq, hq0, a, b, hab⟩
  | negSucc j =>
    obtain ⟨g, p, q, hg, hp, hq, hq0, a, b, hab⟩ := red_nat (j + 1) Q hQ
    refine ⟨g, -Int.ofNat p, q, hg, ?_, hq, hq0, a, -b, by rw [← hab]; lib_int⟩
    show -Int.ofNat (j + 1) = Int.ofNat g * -Int.ofNat p
    rw [hp]
    show -(Int.ofNat g * Int.ofNat p) = Int.ofNat g * -Int.ofNat p
    lib_int

end RedFrac

#print axioms RedFrac.red_nat
#print axioms RedFrac.red_int

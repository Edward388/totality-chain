/-
  lang/SWOdd — T51 / G4 at odd n, **Siegel–Weil for the two classes of level 11 and the congruence mod 5 for
  η(z)²η(11z)²**: for odd n with 11 ∤ n,
    12 σ(n) = 3 r₁(n) + 2 r_A(n),        12 (a(n) − σ(n)) = −5 r_A(n),        a(n) ≡ σ(n) (mod 5),
  where r₁ counts (w₁, w₂) ∈ O² with N w₁ + N w₂ = n, r_A is the theta series of the second class (Iso11E1a) and
  a(n) = [qⁿ] η(z)²η(11z)².  From the mass formula 12 σ(n) = 2 r₁(n) + r₁(2n) (lang/Sw4Final), the first row of the
  Brandt matrix B(2) at odd n, r₁(2n) = r₁(n) + 2 r_A(n) (lang/Iso11T2z.row1, Y1_odd), and r₁ − r_A = 4a (Iso11E1e).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Sw4Final
import lang.Iso11T2z
import lang.SWCong
import lib.Semi
import lib.IntRing

namespace SWOdd

open BijCount (P4 ZZ inB box4)
open YMChain (sumK sumK_ext)
open ZMod (md)
open Iso11E1a (R1 RA one)
open Iso11T2z (S1 SA a)

/-- the indicator of ListCount at level c = k is R1 k. -/
theorem ind_r1 (k : Nat) (c : Int) (hc : c = Int.ofNat k) (v : P4) :
    ListCount.ind (fun w : P4 => Euc11.en w.1 + Euc11.en w.2) c v = R1 k v := by
  unfold ListCount.ind R1
  rw [hc]
  rfl

theorem le_bw (N : Nat) : 12 * (N + 1) ≤ Sw4Swap.Bw N :=
  Nat.le_trans (Iso11T2z.le_mul 12 24 (N + 1) (Iso11T2z.cle _ _ rfl))
    (Nat.le_of_eq (show 24 * (N + 1) = 12 * (2 * (N + 1)) by lib_nat))

/-- **r(n) of Sw4Final is S1 n.** -/
theorem r_one (N : Nat) : Sw4Final.r N 1 = S1 (N + 1) := by
  unfold Sw4Final.r
  rw [sumK_ext ZZ _ _ (ind_r1 (N + 1) (Int.ofNat 1 * Int.ofNat (N + 1)) (show Int.ofNat 1 * Int.ofNat (N + 1) = Int.ofNat (N + 1) from ((fun z : Int => (show (1 : Int) * z = z by lib_int)) (Int.ofNat (N + 1))))) _]
  exact Iso11T2z.R1_ext (N + 1) _ _ (le_bw N) (Iso11T2z.le_mul 12 192 (N + 1) (Iso11T2z.cle _ _ rfl))

/-- **r(2n) of Sw4Final is S1 (2n).** -/
theorem r_two (N : Nat) : Sw4Final.r N 2 = S1 (2 * (N + 1)) := by
  unfold Sw4Final.r
  rw [sumK_ext ZZ _ _ (ind_r1 (2 * (N + 1)) (Int.ofNat 2 * Int.ofNat (N + 1)) rfl) _]
  exact Iso11T2z.R1_ext (2 * (N + 1)) _ _ (Nat.le_refl _)
    (Iso11T2z.le_mul 12 192 (2 * (N + 1)) (Iso11T2z.cle _ _ rfl))

/-- **B(2) row 1 at odd n: r₁(2n) = r₁(n) + 2 r_A(n).** -/
theorem row1_odd (m : Nat) : S1 (2 * (2 * m + 1)) = S1 (2 * m + 1) + 2 * SA (2 * m + 1) := by
  have r := Iso11T2z.row1 (2 * m + 1)
  rw [Iso11T2z.Y1_odd m] at r
  generalize S1 (2 * (2 * m + 1)) = x at r ⊢
  calc x = x + 2 * 0 := by lib_int
    _ = S1 (2 * m + 1) + 2 * SA (2 * m + 1) := r

/-- **Siegel–Weil at odd n, 11 ∤ n: 12 σ(n) = 3 r₁(n) + 2 r_A(n).** -/
theorem siegel_weil (m : Nat) (h11 : ¬ md 10 (2 * m + 1) = 0) :
    12 * SigmaMult.sig (2 * m + 1) = 3 * S1 (2 * m + 1) + 2 * SA (2 * m + 1) := by
  have s := Sw4Final.sw4 (2 * m) ⟨Int.ofNat m, rfl⟩ h11
  rw [r_one, r_two, row1_odd m] at s
  have s' : 12 * SigmaMult.sig (2 * m + 1) = 2 * S1 (2 * m + 1) + (S1 (2 * m + 1) + 2 * SA (2 * m + 1)) := s
  rw [s']
  lib_int

/-- **12 (a(n) − σ(n)) = −5 r_A(n).** -/
theorem exact_odd (m : Nat) (h11 : ¬ md 10 (2 * m + 1) = 0) :
    12 * (a (2 * m + 1) - SigmaMult.sig (2 * m + 1)) = -5 * SA (2 * m + 1) := by
  have e := Iso11T2z.e1a (2 * m + 1)
  have h1 : S1 (2 * m + 1) - SA (2 * m + 1) = 4 * a (2 * m + 1) := by rw [e]; lib_int
  exact SWCong.exact_form _ _ _ _ h1 (siegel_weil m h11).symm

/-- **a(n) ≡ σ(n) (mod 5) for odd n, 11 ∤ n, with a(n) = [qⁿ] η(z)²η(11z)².** -/
theorem cong_odd (m : Nat) (h11 : ¬ md 10 (2 * m + 1) = 0) :
    a (2 * m + 1) - SigmaMult.sig (2 * m + 1) =
      5 * (5 * (a (2 * m + 1) - SigmaMult.sig (2 * m + 1)) + 2 * SA (2 * m + 1)) := by
  have e := Iso11T2z.e1a (2 * m + 1)
  have h1 : S1 (2 * m + 1) - SA (2 * m + 1) = 4 * a (2 * m + 1) := by rw [e]; lib_int
  exact SWCong.cong _ _ _ _ h1 (siegel_weil m h11).symm

end SWOdd

#print axioms SWOdd.ind_r1
#print axioms SWOdd.le_bw
#print axioms SWOdd.r_one
#print axioms SWOdd.r_two
#print axioms SWOdd.row1_odd
#print axioms SWOdd.siegel_weil
#print axioms SWOdd.exact_odd
#print axioms SWOdd.cong_odd

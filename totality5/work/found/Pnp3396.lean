/-
  T330 piece 3396. found/Pnp3396 -- H67 route (i), near-linear decider, step (c4g-9): the round's step bound in closed form.
  The body bound of Pnp3366 satisfies bodyB L m L K + ((12 L + 10 m + 9) K + m) = 13 (L + m + 1) (K + 1) (body_eq), so
  bodyB L m L K <= 13 (L + m + 1) (K + 1) (body_le). With round_stepH of Pnp3395 the round program for the scan step runs
  within (13 (LS + m + 1) (K + 1) + 2) |bs| + 1 steps, where LS is the state bound of Pnp3389 (linear in M, k and the
  context and item lengths), m = pe e (LS + 1) and K = maxR F + 17 depends on the step program only (round_poly): linear
  in the table length |bs| = 2^k for fixed state size.
    * body_eq, body_le, round_poly.
  CIC dependence: none.
-/
import found.Pnp3395
import lib.Semi
namespace Found.Pnp3396
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Pnp614 (cList)
open Found.Owf127 (maxR)
open Found.Pnp3035 (NPinP)
open Found.Pnp3366 (bodyB)
open Found.Pnp3368 (scanP pickA)
open Found.Pnp3379 (cSP itemM)
open Found.Pnp3384 (nxR)
open Found.Pnp3385 (stS)
open Found.Pnp3386 (candN)
open Found.Pnp3389 (LS)
open Found.Pnp3392 (roundP exR)
open Found.Pnp3112 (seedL)

theorem body_eq (L m K : Nat) : bodyB L m L K + ((12 * L + 10 * m + 9) * K + m) = 13 * (L + m + 1) * (K + 1) := by
  show ((3 * L + 1) + (3 * L + 1) + 1 + m) + ((m + m + 2) + ((3 * m + 1) + (3 * m + 1)) + (L + 1 + m + (m + m + 2) + 1) * (K + 1))
    + ((3 * L + 1) + (3 * L + 1)) + ((12 * L + 10 * m + 9) * K + m) = 13 * (L + m + 1) * (K + 1)
  lib_nat

theorem body_le (L m K : Nat) : bodyB L m L K <= 13 * (L + m + 1) * (K + 1) := by
  rw [<- body_eq L m K]
  exact Nat.le_add_right _ _

/-- **one round of the scan: closed-form step bound.** -/
theorem round_poly (hp : NPinP) : Exists fun F : List Ins => Exists fun e : PE =>
    forall (n L l hh M k : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y0 : List Bool)
      (_ : y0.length = k) (bs : List Bool) (s S T C Tc U Tb : Nat)
      (_ : S < s) (_ : T < s) (_ : C < s) (_ : Tc < s) (_ : U < s) (_ : Tb < s)
      (_ : Nat.beq S T = false) (_ : Nat.beq S C = false) (_ : Nat.beq S Tc = false) (_ : Nat.beq S U = false)
      (_ : Nat.beq T C = false) (_ : Nat.beq T Tc = false) (_ : Nat.beq T U = false)
      (_ : Nat.beq C Tc = false) (_ : Nat.beq C U = false) (_ : Nat.beq Tc U = false)
      (_ : Nat.beq Tb S = false) (_ : Nat.beq Tb T = false) (_ : Nat.beq Tb C = false)
      (_ : Nat.beq Tb Tc = false) (_ : Nat.beq Tb U = false) (x : Nat -> List Bool)
      (_ : x S = stS (M + 1) [] y0 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)))
      (_ : x Tb = bs) (_ : x T = []) (_ : x C = []) (_ : x Tc = []) (_ : x U = [])
      (_ : forall d, x (d + s) = []),
    Exists fun N => Exists fun y =>
      N <= (13 * (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k +
          pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1) + 1) * (maxR F + 17 + 1) + 2)
          * bs.length + 1 /\
      Runs (roundP s S T C Tc U Tb (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1)) F)
        N 0 x (exR s (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1)) F) y /\
      y S = stS (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), y0) bs).1.1
        (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), y0) bs).1.2
        (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), y0) bs).2
        (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) := by
  have ⟨F, e, hR⟩ := Found.Pnp3395.round_stepH hp
  refine ⟨F, e, ?_⟩
  intro n L l hh M k g P y0 hy0 bs s S T C Tc U Tb a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 x x1 x2 x3 x4 x5 x6 x7
  have ⟨N, y, h1, h2, h3⟩ := hR n L l hh M k g P y0 hy0 bs s S T C Tc U Tb a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20 a21 x x1 x2 x3 x4 x5 x6 x7
  exact ⟨N, y, Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (body_le _ _ _) 2)) 1),
    h2, h3⟩

end Found.Pnp3396

#print axioms Found.Pnp3396.body_eq
#print axioms Found.Pnp3396.body_le
#print axioms Found.Pnp3396.round_poly

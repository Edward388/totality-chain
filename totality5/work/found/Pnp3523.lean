/-
  T330 piece 3523. found/Pnp3523 -- chain 3, step c5d-13n: the moduli bound of the msOf loop from one final bound.
  The j-th fold modulus is sqNat (k_j + 1) (depth2 N_j). It is monotone in both arguments (sqM, sqNat_mono_j,
  depth2_mono), and N_j <= N_J (dnS_le, Pnp3520). So if every head layer has k_j + 1 <= P and sqNat P (depth2 N_J) <= M,
  the moduli bound hQ of vb_msOfF (Pnp3522) holds (hQ_of).
    * sqM, hQ_of.
  CIC dependence: none.
-/
import found.Pnp3520
import lib.acc.AccSeedSize
namespace Found.Pnp3523
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3518 (HdOk)

theorem sqM {m m' : Nat} (h : m <= m') : forall j, LibAccEvalI.sqNat m j <= LibAccEvalI.sqNat m' j
  | 0 => h
  | j + 1 => Nat.mul_le_mul (sqM h j) (sqM h j)

/-- **the moduli bound from one final bound.** -/
theorem hQ_of (M P : Nat) (Gl : List (Ty.D glTy)) (B : List (Nat × Nat)) (D N J : Nat) (hH : HdOk B D N J)
    (hK : forall j, j < J -> Nat.succ (hdL (tlN j Gl)).2.1 <= P)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS B D N J).2.2) <= M) :
    forall j, j < J -> LibAccEvalI.sqNat (Nat.succ (hdL (tlN j Gl)).2.1) (LibAccDepth2.depth2 (dnS B D N j).2.2) <= M :=
  fun j hj =>
    have hNj := (Found.Pnp3520.dnS_le B D N J hH j J (Nat.le_of_lt hj) (Nat.le_refl J)).2
    Nat.le_trans (sqM (hK j hj) _)
      (Nat.le_trans (LibAccSeedSize.sqNat_mono_j P (LibAccSeedSize.depth2_mono hNj)) hP)

end Found.Pnp3523

#print axioms Found.Pnp3523.sqM
#print axioms Found.Pnp3523.hQ_of

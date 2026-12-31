/-
  T330 piece 3545. found/Pnp3545 -- chain 3, step c5d-14g: the layer condition hK of vb_ffMsT from window 4's data.
  If every layer of a list Gl has k + 1 <= P (window 4's AllKle P), then every entry of its code list Gl.map encGL
  has k + 1 <= P (allK_mem), so each head of a suffix of the code list does (hK_of_allK, with hd_mem of Pnp3527).
  For the formula's layer list window 4's allKle_glOf gives AllKle (K + 1) when every modulus index is at most K, and
  den_glT (Pnp3342) says glT denotes that code list, so hK holds with P = K + 1 (hK_glT).
    * allK_mem, hK_of_allK, hK_glT.
  CIC dependence: none.
-/
import found.Pnp3527
import found.Pnp3342
import lib.acc.AccMixedBX
namespace Found.Pnp3545
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3514 (tlN)
open Found.Pnp3516 (hdL)

theorem allK_mem (P : Nat) : forall (Gl : LibAccTopMajC.GL), LibAccMixedSize.AllKle P Gl ->
    forall y, List.Mem y (Gl.map encGL) -> Nat.succ y.2.1 <= P
  | [], _, _, h => nomatch h
  | (_, _, _, _) :: _, h, _, .head _ => h.1
  | (_, _, _, _) :: Gl, h, y, .tail _ hm => allK_mem P Gl h.2 y hm

theorem hK_of_allK (P : Nat) (Gl : LibAccTopMajC.GL) (h : LibAccMixedSize.AllKle P Gl) :
    forall j, j < (Gl.map encGL).length -> Nat.succ (hdL (tlN j (Gl.map encGL))).2.1 <= P :=
  fun j hj => allK_mem P Gl h _ (Found.Pnp3527.hd_mem (Gl.map encGL) j hj)

/-- **hK for the layer-list term glT.** -/
theorem hK_glT {G : List Ty} (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (kd B Lm : Tm G .nat) (bits : Tm G (.list .bool)) (r : Env G) (f : Found.Pnp815.AF)
    (hb : den bits r = Found.Pnp821.encA f []) (hm : LibAccPrimeList.ModsOK (fun m => m <= M) f) (K : Nat)
    (hkd : Nat.le (den kd r) K) (hps : forall i : Nat, Nat.lt i (den R r) -> LibAccPrimeList.nthD (den psL r) i <= K) :
    forall j, j < (den (Found.Pnp3342.glT n R psL fac M kd B Lm bits) r).length ->
      Nat.succ (hdL (tlN j (den (Found.Pnp3342.glT n R psL fac M kd B Lm bits) r))).2.1 <= K + 1 := by
  rw [Found.Pnp3342.den_glT n R psL fac M kd B Lm bits r f hb hm]
  exact hK_of_allK (K + 1) _ (LibAccMixedBX.allKle_glOf _ _ _ _ K _ _ hkd hps _)

end Found.Pnp3545

#print axioms Found.Pnp3545.allK_mem
#print axioms Found.Pnp3545.hK_of_allK
#print axioms Found.Pnp3545.hK_glT

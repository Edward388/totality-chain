/-
  T330 piece 285. found/Pnp285 -- the exponential diagonal language on the track machine (route W,
  step W4c (2)).

  The one register program PX Fs cf that decides LX (Pnp283.lx_dec) runs on the concrete track
  machine mach (PX Fs cf) R W with R = 14 + (sumR + 3) registers (Pnp59.progOK_sum) and W = |PX|
  (Pnp58.tm_runs): from the start tape of x, within txN |x| = pxN |x| * pe stepE (|x| + pxN |x|)
  steps, the machine has its head at 0, is in the state of the end of PX, and lays registers y
  with outBit (y 16) = LX x. The bound txN is exponential (Pnp284.EB).
    * RX, WX, txN, mul_mono, lx_tm, eb_txN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp284
import found.Pnp59

namespace Found.Pnp285

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp44 (TCk tmRun)
open Found.Pnp53 (RegsAt)
open Found.Pnp54 (stepE)
open Found.Pnp56 (mach code trA trV)
open Found.Pnp58 (startT tm_runs)
open Found.Pnp59 (inpR sumR progOK_sum regSz_inp)
open Found.Owf4 (outBit)
open Found.Pnp283 (PX pxN lx_dec)
open Found.Pnp284 (EB eb_mul eb_pe eb_add eb_id eb_pxN)

def RX (Fs : List (List Ins)) (cf : PE) : Nat := 14 + (sumR (PX Fs cf) + 3)
def WX (Fs : List (List Ins)) (cf : PE) : Nat := (PX Fs cf).length

/-- The step bound on the track machine. -/
def txN (Fs : List (List Ins)) (cf : PE) (n : Nat) : Nat := pxN Fs cf n * pe stepE (n + pxN Fs cf n)

theorem mul_mono (N B a : Nat) (h : N <= B) : N * pe stepE (a + N) <= B * pe stepE (a + B) :=
  Nat.mul_le_mul h (Found.Pnp3.pe_mono _ _ (Nat.add_le_add_left h a) stepE)

theorem lx_tm : Exists fun Fs : List (List Ins) => Exists fun cf : PE => forall x : List Bool,
    Exists fun K => Exists fun y : Nat -> List Bool => K <= txN Fs cf x.length /\
      (tmRun (mach (PX Fs cf) (RX Fs cf) (WX Fs cf)) K (TCk.mk (startT (RX Fs cf) (inpR x)) 0 (code (WX Fs cf) 0))).pos = 0 /\
      (tmRun (mach (PX Fs cf) (RX Fs cf) (WX Fs cf)) K (TCk.mk (startT (RX Fs cf) (inpR x)) 0 (code (WX Fs cf) 0))).q =
        code (WX Fs cf) (PX Fs cf).length /\
      RegsAt (tmRun (mach (PX Fs cf) (RX Fs cf) (WX Fs cf)) K (TCk.mk (startT (RX Fs cf) (inpR x)) 0 (code (WX Fs cf) 0))).tape
        trA (trV (RX Fs cf)) (RX Fs cf) 0 y /\
      outBit (y 16) = Found.Pnp281.LX x :=
  match lx_dec with
  | Exists.intro Fs (Exists.intro cf hD) => Exists.intro Fs (Exists.intro cf (fun x => by
    have ⟨N, y, hN, hr, _, hout⟩ := hD x
    have ⟨K, hK, h1, h2, h3⟩ := tm_runs (PX Fs cf) (RX Fs cf) (WX Fs cf) (Nat.le_refl _) (progOK_sum (PX Fs cf))
      N 0 (PX Fs cf).length (inpR x) y hr
    refine Exists.intro K (Exists.intro y (And.intro ?_ (And.intro h1 (And.intro h2 (And.intro h3 hout)))))
    have e : Found.Pnp54.regSz (inpR x) (RX Fs cf) = x.length := regSz_inp x (sumR (PX Fs cf) + 3)
    rw [e] at hK
    exact Nat.le_trans hK (mul_mono N _ x.length hN)))

theorem eb_txN (Fs : List (List Ins)) (cf : PE) : EB (txN Fs cf) :=
  eb_mul _ _ (eb_pxN Fs cf) (eb_pe _ (eb_add _ _ eb_id (eb_pxN Fs cf)) stepE)

end Found.Pnp285

#print axioms Found.Pnp285.mul_mono
#print axioms Found.Pnp285.lx_tm
#print axioms Found.Pnp285.eb_txN

/-
  T330 piece 1384. found/Pnp1384 -- the source start hypothesis (route (a)-2, step (viii), PNP_MAP
  note 91 progress 72): when segment d of register r has the last toucher w' (srcV = some w') and the
  skeleton cell of w' and r starts at low' + 2^s hi', the segment start of the source srcK is the
  segment start of that number (hst_of); this is the hypothesis hst0 / hst1 of fld_win (Pnp1383) once
  the checker reads the skeleton cell of the node named by the claim. hfl_of: the flag off means no
  source when the flag is the claimed source flag).

  hst_of, hfl_of.
    * hst_of, hfl_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1383

namespace Found.Pnp1384

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1320 (srcV srcK)

theorem hst_of (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (w r d w' L : Nat) (lo' : Nat)
    (hs : srcV sz H w r d = some w') (hc : nthP (H w') r = (lo', L)) :
    srcK sz H w r d = segI sz lo' * sz := by
  show (match srcV sz H w r d with | none => 0 | some w'' => segI sz (nthP (H w'') r).1 * sz) = _
  rw [hs]
  show segI sz (nthP (H w') r).1 * sz = _
  rw [hc]

theorem hfl_of (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (w r d : Nat) (fl : Bool)
    (hf : fl = false <-> srcV sz H w r d = none) : fl = false -> srcV sz H w r d = none := hf.1

end Found.Pnp1384

#print axioms Found.Pnp1384.hst_of
#print axioms Found.Pnp1384.hfl_of

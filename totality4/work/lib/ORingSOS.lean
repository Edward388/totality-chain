/-
  lib/ORingSOS.lean — T46 shared library, cycle 162: sum-of-squares inequality tactic `lib_o_sos K O [t…] [h…]` for YMChain.ORing.

  b − a = Σ tᵢ² + Σ eⱼ (lib_ring), hⱼ : O.le 0 eⱼ ⇒ O.le a b.
  Tests: 2ab ≤ a² + b²;  0 ≤ c ⇒ a² c ≤ a² c + c.
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge
import lib.OrdSOS

namespace LibORSOS
open DetChain LibRing LibCS LibGron Lean Meta Elab Tactic

elab "lib_o_sos" K:term:max O:term:max " [" ts:term,* "]" " [" hs:term,* "]" : tactic => withMainContext do
  let P ← `(LibORB.posOf $K $O)
  let mut acc ← `(LibOrdSOS.start $K $P)
  for t in ts.getElems do
    acc ← `(LibOrdSOS.acc_sq $K $P $t $acc)
  for h in hs.getElems do
    acc ← `(LibOrdSOS.acc_nn $K $P $acc $h)
  evalTactic (← `(tactic| exact LibORB.toO $K $O (LibOrdSOS.fin $K $P $acc (by lib_ring))))

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem t1 (a b : R) : O.le (K.add (K.mul a b) (K.mul a b)) (K.add (K.mul a a) (K.mul b b)) := by
  lib_o_sos K O [sub K a b] []

theorem t2 (a c : R) (hc : O.le K.zero c) : O.le (K.mul (K.mul a a) c) (K.add (K.mul (K.mul a a) c) c) := by
  lib_o_sos K O [] [hc]

end LibORSOS

#print axioms LibORSOS.t1
#print axioms LibORSOS.t2

/-
  lib/OrdSOS.lean — T46 shared library, cycle 158: sum-of-squares inequality tactic for ordered rings `lib_nn_sos K P [t…] [h…]`.

  sub b a = Σ tᵢ·tᵢ + Σ eⱼ (ring identity, lib_ring), hⱼ : P.nn eⱼ ⇒ le a b.   (LibSOS.lib_sos is integers only)
    acc_sq, acc_nn, fin
  Tests: 2ab ≤ a² + b²;  0 ≤ c ⇒ a² c ≤ a² c + c.
  Lean 4 core only, no axioms.
-/
import lib.OField

namespace LibOrdSOS
open DetChain LibRing LibCS LibGron Lean Meta Elab Tactic

variable {R : Type} (K : CRing R) (P : Pos K)

theorem start : P.nn K.zero := P.nn_zero
theorem acc_sq {S : R} (t : R) (h : P.nn S) : P.nn (K.add S (K.mul t t)) := P.nn_add _ _ h (P.nn_sq t)
theorem acc_nn {S e : R} (h : P.nn S) (he : P.nn e) : P.nn (K.add S e) := P.nn_add _ _ h he
theorem fin {S a b : R} (h : P.nn S) (e : sub K b a = S) : le K P a b := by unfold le; rw [e]; exact h

elab "lib_nn_sos" K:term:max P:term:max " [" ts:term,* "]" " [" hs:term,* "]" : tactic => withMainContext do
  let mut acc ← `(LibOrdSOS.start $K $P)
  for t in ts.getElems do
    acc ← `(LibOrdSOS.acc_sq $K $P $t $acc)
  for h in hs.getElems do
    acc ← `(LibOrdSOS.acc_nn $K $P $acc $h)
  evalTactic (← `(tactic| exact LibOrdSOS.fin $K $P $acc (by lib_ring)))

theorem t1 (a b : R) : le K P (K.add (K.mul a b) (K.mul a b)) (K.add (K.mul a a) (K.mul b b)) := by
  lib_nn_sos K P [sub K a b] []

theorem t2 (a c : R) (hc : P.nn c) : le K P (K.mul (K.mul a a) c) (K.add (K.mul (K.mul a a) c) c) := by
  lib_nn_sos K P [] [hc]

end LibOrdSOS

#print axioms LibOrdSOS.t1
#print axioms LibOrdSOS.t2

#print axioms LibOrdSOS.start
#print axioms LibOrdSOS.acc_sq
#print axioms LibOrdSOS.acc_nn
#print axioms LibOrdSOS.fin

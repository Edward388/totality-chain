/-
  lib/ORingLC2.lean — T46 shared library, cycle 177: general-coefficient linear combination inequality for ORing `lib_o_le_lc' K O [h…] [c…] [hc…]`.

  O.le xᵢ yᵢ, O.le 0 cᵢ, b − a = Σ cᵢ (yᵢ − xᵢ) (lib_ring) ⇒ O.le a b.
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge
import lib.OrdLeLC2

namespace LibORLC2
open DetChain LibRing LibCS LibGron Lean Meta Elab Tactic

elab "lib_o_le_lc'" K:term:max O:term:max " [" hs:term,* "]" " [" cs:term,* "]" " [" hcs:term,* "]" : tactic => withMainContext do
  let hs := hs.getElems
  let cs := cs.getElems
  let hcs := hcs.getElems
  if hs.size != cs.size || hs.size != hcs.size then throwError "lib_o_le_lc': list lengths differ"
  let P ← `(LibORB.posOf $K $O)
  let mut acc ← `(LibOrdLeLC.start $K $P)
  for i in [0:hs.size] do
    acc ← `(LibOrdLeLC2.step' $K $P (c := $(cs[i]!)) $(hcs[i]!) $acc (LibORB.ofO $K $O $(hs[i]!)))
  evalTactic (← `(tactic| exact LibORB.toO $K $O (LibOrdLeLC.fin $K $P $acc (by lib_ring))))

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem t1 (x y c : R) (hc : O.le K.zero c) (h : O.le x y) : O.le (K.mul c x) (K.mul c y) := by
  lib_o_le_lc' K O [h] [c] [hc]

end LibORLC2

#print axioms LibORLC2.t1

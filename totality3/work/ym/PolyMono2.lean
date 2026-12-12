/-
  ym/PolyMono2 — T45, G56e-4b5 [T1] (R2a): nested tensors of PolyBox with nonnegative entries (Nat pairs (p, q),
  q ≤ p) at nonnegative atoms:
      nest_nn      0 ≤ evNest X1 W1 X2 W2 X3 W3 T
      nest_mono2   0 ≤ X2 ≤ X2'  ⇒  evNest … X2 … T ≤ evNest … X2' … T
  Lean 4 core only, no axioms.
-/
import ym.PolyMono

namespace PolyMono2

open DetChain LibRing PolyBox

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

def nn1 (t : List (Nat × Nat)) : Bool := allT nn0 t
def nn2 (t : List (List (Nat × Nat))) : Bool := allT nn1 t
def nn3 (T : List (List (List (Nat × Nat)))) : Bool := allT nn2 T

theorem lv1 (h1 : O.le K.zero K.one) (X3 W3 : R) (hX3 : O.le K.zero X3) (hW3 : O.le K.zero W3) (n3 : Nat)
    (t : List (Nat × Nat)) (h : nn1 t = true) : O.le K.zero (ev1 K X3 W3 n3 t) :=
  PolyBox.ev_nn K (ev0 K) O h1 nn0 (hnn0 K O h1) X3 W3 hX3 hW3 t n3 h

theorem lv2 (h1 : O.le K.zero K.one) (X2 W2 X3 W3 : R) (hX2 : O.le K.zero X2) (hW2 : O.le K.zero W2)
    (hX3 : O.le K.zero X3) (hW3 : O.le K.zero W3) (n2 n3 : Nat)
    (t : List (List (Nat × Nat))) (h : nn2 t = true) : O.le K.zero (ev2 K X2 W2 X3 W3 n2 n3 t) :=
  PolyBox.ev_nn K (ev1 K X3 W3 n3) O h1 nn1 (lv1 K O h1 X3 W3 hX3 hW3 n3) X2 W2 hX2 hW2 t n2 h

theorem nest_nn (h1 : O.le K.zero K.one) (X1 W1 X2 W2 X3 W3 : R) (hX1 : O.le K.zero X1) (hW1 : O.le K.zero W1)
    (hX2 : O.le K.zero X2) (hW2 : O.le K.zero W2) (hX3 : O.le K.zero X3) (hW3 : O.le K.zero W3) (n1 n2 n3 : Nat)
    (T : List (List (List (Nat × Nat)))) (h : nn3 T = true) :
    O.le K.zero (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) :=
  PolyBox.ev_nn K (ev2 K X2 W2 X3 W3 n2 n3) O h1 nn2 (lv2 K O h1 X2 W2 X3 W3 hX2 hW2 hX3 hW3 n2 n3) X1 W1 hX1 hW1 T n1 h

theorem nest_mono2 (h1 : O.le K.zero K.one) (X1 W1 X2 X2' W2 X3 W3 : R) (hX1 : O.le K.zero X1) (hW1 : O.le K.zero W1)
    (hX2 : O.le K.zero X2) (hXX : O.le X2 X2') (hW2 : O.le K.zero W2) (hX3 : O.le K.zero X3) (hW3 : O.le K.zero W3)
    (n1 n2 n3 : Nat) (T : List (List (List (Nat × Nat)))) (h : nn3 T = true) :
    O.le (evNest K X1 W1 X2 W2 X3 W3 n1 n2 n3 T) (evNest K X1 W1 X2' W2 X3 W3 n1 n2 n3 T) :=
  PolyMono.evB_mono_ev K O h1 nn2 (ev2 K X2 W2 X3 W3 n2 n3) (ev2 K X2' W2 X3 W3 n2 n3)
    (fun t ht => PolyMono.evB_mono_X K O h1 nn1 (ev1 K X3 W3 n3) (lv1 K O h1 X3 W3 hX3 hW3 n3) X2 X2' W2 hX2 hXX hW2
      t n2 ht) X1 W1 hX1 hW1 T n1 h

end PolyMono2

#print axioms PolyMono2.lv1
#print axioms PolyMono2.lv2
#print axioms PolyMono2.nest_nn
#print axioms PolyMono2.nest_mono2

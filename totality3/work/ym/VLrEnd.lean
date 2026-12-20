/-
  ym/VLrEnd — T45, G78m 6f-A′-2c: the end condition II(n) ≤ 0 for the box coefficients (VBoxRec), n + 3 ≤ L.
  With c(n+1) = c(n+3) − 2Q^((n+3)²)·G(n+3) (the recursion) and c(n+3) ≥ 0:
      II(n) = 2Q^((n+3)²)(n+4)Q²·((n+2)G(n+2) − (n+1)Q²G(n+3)) − KK(n)·c(n+3)
    ii_id    the identity above
    ii_end   **II(n) ≤ 0** when (n+2)G(n+2) ≤ (n+1)Q²G(n+3) (VLrEndM.mom_end) and KK(n) ≥ 0
  Lean 4 core only, no axioms.
-/
import ym.VBoxRec
import ym.VLrConc
import ym.VOneCutB

namespace VLrEnd

open YMChain LinkIntegral SU2Char VLrRec VBoxRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ii_id (Q : R) (G c : Nat → R) (n : Nat) (r : Rec K Q G c (n + 1)) :
    II K Q G c n = K.add (K.mul (K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (K.mul (cN K (n + 4)) (pwR K Q 2)))
        (K.add (K.mul (cN K (n + 2)) (G (n + 2))) (K.neg (K.mul (K.mul (cN K (n + 1)) (pwR K Q 2)) (G (n + 3))))))
      (K.neg (K.mul (KK K Q n) (c (n + 3)))) := by
  have r' : c (n + 3) = K.add (c (n + 1)) (K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (G (n + 3))) := r
  unfold II PP KK
  rw [r', VLrConc.pw4]
  generalize c (n + 1) = c1
  generalize pwR K Q ((n + 3) * (n + 3)) = B
  generalize pwR K Q 2 = z
  generalize G (n + 2) = g2
  generalize G (n + 3) = g3
  have c2 : cN K (n + 2) = K.add K.one (cN K (n + 1)) := rfl
  have c3 : cN K (n + 3) = K.add K.one (K.add K.one (cN K (n + 1))) := rfl
  have c4 : cN K (n + 4) = K.add K.one (K.add K.one (K.add K.one (cN K (n + 1)))) := rfl
  rw [c2, c3, c4]
  generalize cN K (n + 1) = a
  unfold cN
  ring_z

theorem ii_end (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (L n : Nat) (hL : n + 3 ≤ L)
    (hk : O.le K.zero (KK K Q n))
    (hm : O.le (K.mul (cN K (n + 2)) (gg K Q L (n + 2))) (K.mul (K.mul (cN K (n + 1)) (pwR K Q 2)) (gg K Q L (n + 3)))) :
    O.le (II K Q (gg K Q L) (cc K Q L) n) K.zero := by
  have r := VBoxRec.rec K Q L (n + 1) hL
  rw [ii_id K Q _ _ n r]
  have c3 := VBoxRec.cc_nn K O h1 Q hQ L (n + 3)
  have d := VHPart.le_sub K O _ _ hm
  have pB := ThetaDup5.pw_nn K O Q hQ h1 ((n + 3) * (n + 3))
  have p2 := ThetaDup5.pw_nn K O Q hQ h1 2
  have co := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) pB) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 4)) p2)
  have y := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ co d) (O.mul_nonneg _ _ hk c3)
  refine VOneCutB.np_of_nn K O _ _ y ?_
  generalize K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (K.mul (cN K (n + 4)) (pwR K Q 2)) = C
  generalize K.mul (cN K (n + 2)) (gg K Q L (n + 2)) = u
  generalize K.mul (K.mul (cN K (n + 1)) (pwR K Q 2)) (gg K Q L (n + 3)) = v
  generalize K.mul (KK K Q n) (cc K Q L (n + 3)) = t
  lib_ring

#print axioms VLrEnd.ii_id
#print axioms VLrEnd.ii_end

end VLrEnd

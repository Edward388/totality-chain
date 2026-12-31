/-
  T330 piece 3654. found/Pnp3654 -- chain 3, step c5d-15h: the value bound of window 4's moduli list FDQ with the seed
  table computed by the front program.
  ffMsQT (Pnp3348) is the moduli loop msOfT over the layer list GQT, its bound list bdOfT GQT (meT ...), the start depth
  1 and the seed count ffSQT. GQT denotes window 4's layer list glOf (den_GQT), so vb_msGl (Pnp3651) applies with that
  list: given window 4's static data GLStat of the list, the value bounds of the layer list, the largest-exponent term
  (vb_meT, Pnp3647/Pnp3650) and the seed count (vb_ffSQ, Pnp3653), LayOK at every layer and the code and final-value
  conditions, ffMsQT has value bound V (vb_ffMsQ).
    * vb_ffMsQ.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3651
import found.Pnp3348

namespace Found.Pnp3654
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3046 (meT tabE)
open Found.Pnp3306 (glTy)
open Found.Pnp3307 (bdOfT)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3648 (LayOK)

variable {G : List Ty}

/-- **the value bound of the moduli list with the front-computed seed table.** -/
theorem vb_ffMsQ (n : Tm G .nat) (R0 : Nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (kd B : Tm G .nat) (bits : Tm G (.list .bool)) (r : Env G) (f : Found.Pnp815.AF)
    (hb : den bits r = Found.Pnp821.encA f []) (hm : LibAccPrimeList.ModsOK (fun m => m <= M) f)
    (Ms V P X Mb E0 : Nat) (h3 : 3 * (6 * Ms + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc Ms <= V) (h3M : 3 <= Ms)
    (hst : LibAccMajFinal.GLStat E0 (LibAccToLCGL.glOf (LibAccToLC.toSlots (den n r) R0 (den psL r) fac f) R0 (den psL r) (den kd r) (den B r)
        (LibAccSymClosedMD.tF (den n r) R0 (den psL r) fac f (LibAccSymClosedMD.LmOf R0 (Found.Pnp815.dpA f))) (Nat.succ (LibAccSymClosedMD.LmOf R0 (Found.Pnp815.dpA f)))))
    (hG : VB V (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r) (hE : VB V (meT (tabE fac M) bits) r) (hN : VB V (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r)
    (hb3 : 3 * (6 * Mb + 2) + 2 <= V) (hb8 : 6 * 8 + 2 <= V) (h8M : 8 <= Mb) (hEM : Nat.le (den (meT (tabE fac M) bits) r) Mb)
    (hout : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r))).length <= V)
    (hall : forall y, List.Mem y (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r) -> LayOK Mb (den (meT (tabE fac M) bits) r) y.2.2.1 y.2.2.2 y.2.1)
    (h1 : 1 <= X) (xG : (cV (vc (.list glTy) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r))).length <= X)
    (xB : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r))).length <= X) (xM : Ms <= X)
    (xJ : (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length <= X)
    (hX : 64 * (X * X) <= V) (h20 : 20 <= V)
    (pN : Nat.le 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r))
    (hK : forall j, j < (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length -> Nat.succ (hdL (tlN j (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r))).2.1 <= P)
    (hDJ : (dnS (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r) 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length).2.1 <= Ms)
    (hNJ : 16 * (dnS (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r) 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length).2.2 + 4 <= Ms)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r) 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length).2.2) <= Ms) :
    VB V (Found.Pnp3348.ffMsQT n R0 psL fac M kd B bits) r :=
  Found.Pnp3651.vb_msGl Ms V P X Mb h3 h8 hS h3M (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits) (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r _
    (Found.Pnp3348.den_GQT n R0 psL fac M kd B bits r f hb hm) E0 hst hG hE hN hb3 hb8 h8M hEM hout hall
    h1 xG xB xM xJ hX h20 pN hK hDJ hNJ hP

end Found.Pnp3654

#print axioms Found.Pnp3654.vb_ffMsQ

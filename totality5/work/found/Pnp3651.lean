/-
  T330 piece 3651. found/Pnp3651 -- chain 3, step c5d-15e: the moduli loop over any term for window 4's layer list.
  For a layer-list term Gt whose value is Gl.map encGL (glT on codes, glOfT on slot lists, Pnp3342/Pnp3487), the
  bound-list term bdOfT Gt E has value bound V when LayOK holds at every entry (vb_bdOfT of Pnp3509 with hx_of of
  Pnp3648); its value is bdOf (den E) Gl (den_bdOfT), so the head-layer positivity HdOk follows from window 4's static
  data GLStat (npos_of_glStat of Pnp3540 and hdOk_bdOf of Pnp3539, with map_len of Pnp3088). Plugging these and the start depth numT 1 into vb_msOfX
  (Pnp3537) leaves only the value bound of the seed count, the code bounds, the layer condition hK and the three
  final-value conditions (vb_msGl).
    * vb_msGl.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3648
import found.Pnp3540
import found.Pnp3537
import found.Pnp3088

namespace Found.Pnp3651
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT)
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3307 (bdOfT)
open Found.Pnp3308 (msOfT)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3518 (HdOk)
open Found.Pnp3648 (LayOK hx_of)

variable {G : List Ty}

/-- **the moduli loop over a term for window 4's layer list.** -/
theorem vb_msGl (M V P X Mb : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc M <= V) (h3M : 3 <= M)
    (Gt : Tm G (.list glTy)) (E Nt : Tm G .nat) (r : Env G) (Gl : LibAccTopMajC.GL)
    (hden : den Gt r = Gl.map encGL) (E0 : Nat) (hst : LibAccMajFinal.GLStat E0 Gl)
    (hG : VB V Gt r) (hE : VB V E r) (hN : VB V Nt r)
    (hb3 : 3 * (6 * Mb + 2) + 2 <= V) (hb8 : 6 * 8 + 2 <= V) (h8M : 8 <= Mb) (hEM : Nat.le (den E r) Mb)
    (hout : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT Gt E) r))).length <= V)
    (hall : forall y, List.Mem y (den Gt r) -> LayOK Mb (den E r) y.2.2.1 y.2.2.2 y.2.1)
    (h1 : 1 <= X) (xG : (cV (vc (.list glTy) (den Gt r))).length <= X)
    (xB : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT Gt E) r))).length <= X) (xM : M <= X) (xJ : (den Gt r).length <= X)
    (hX : 64 * (X * X) <= V) (h20 : 20 <= V)
    (pN : Nat.le 1 (den Nt r))
    (hK : forall j, j < (den Gt r).length -> Nat.succ (hdL (tlN j (den Gt r))).2.1 <= P)
    (hDJ : (dnS (den (bdOfT Gt E) r) 1 (den Nt r) (den Gt r).length).2.1 <= M)
    (hNJ : 16 * (dnS (den (bdOfT Gt E) r) 1 (den Nt r) (den Gt r).length).2.2 + 4 <= M)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den (bdOfT Gt E) r) 1 (den Nt r) (den Gt r).length).2.2) <= M) :
    VB V (msOfT Gt (bdOfT Gt E) (numT 1) Nt) r := by
  have hB : VB V (bdOfT Gt E) r :=
    Found.Pnp3509.vb_bdOfT Mb V hb3 hb8 h8M Gt E r hG hE hEM hout (hx_of Mb (den E r) (den Gt r) hall)
  have hH : HdOk (den (bdOfT Gt E) r) 1 (den Nt r) (den Gt r).length := by
    rw [Found.Pnp3307.den_bdOfT Gt E r Gl hden, hden, Found.Pnp3088.map_len]
    exact Found.Pnp3539.hdOk_bdOf (den E r) 1 (den Nt r) Gl (Found.Pnp3540.npos_of_glStat E0 Gl hst)
  exact Found.Pnp3537.vb_msOfX M V P X h3 h8 hS h3M Gt (bdOfT Gt E) (numT 1) Nt r hG hB
    (Found.Pnp3405.vb_numT V r 1 (Nat.le_trans (Nat.le_of_eq rfl) h8)) hN h1 xG xB xM xJ hX h20
    (Nat.le_refl 1) pN hH hK hDJ hNJ hP

end Found.Pnp3651

#print axioms Found.Pnp3651.vb_msGl

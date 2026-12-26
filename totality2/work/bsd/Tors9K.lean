/-
  bsd/Tors9K.lean — BSD goal T39F-E1c-4 -13 (the two-torsion branch of the cover over Q[t]/(g)): for a point
  P = [x : y : 1] of E with s = 2y + a1 x + a3 = 0 (a point of order two) and Delta nonzero in K, the cover
  cov E = [L9, L6] (bsd/MapsAtO) sends the pair (P, P) to O = [0 : 1 : 0]:
    the L9 value at (P, P) is [0 : Y3 : 0] with 2 Y3 = -6 Fx^3 (bsd/Tors9.y3_tors, x3_tors, and
    bsd/Diag9K.z3_diag_k), Fx is nonzero because -64 Delta = gamma Fx there (bsd/Tors9.disc_tors), and the L6 value
    at (P, P) is zero (bsd/MapsDiag.six_zero).
    qI_ne, int_nz, castZ_nz   nonzero integers stay nonzero in K (1 /= 0)
    fx_nz        Fx /= 0 at a point of E with s = 0 when Delta /= 0
    x3_tors_k    X3(P, P) = 0 when s = 0
    z3_tors_k    Z3(P, P) = 0 when s = 0
    y3_key       the algebra behind y3_nz
    y3_nz        Y3(P, P) /= 0 when s = 0 and Fx /= 0
    maps_tors    the statement
  Lean 4 core plus bsd/Tors9, bsd/Diag9K, bsd/LawTup9/EY, bsd/MapsDiag, bsd/PropO, bsd/QCls. Proofs by hand.
-/
import bsd.Tors9
import bsd.Diag9K
import bsd.LawTup9.EY
import bsd.MapsDiag
import bsd.PropO
import bsd.QCls

namespace Tors9K
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

theorem qI_ne (z : Int) (hz : z ≠ 0) : qI z ≠ zeroQ := QCls.normQ_ne_zero (Nat.succ_pos 0) hz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **A nonzero integer is not zero in K.** -/
theorem int_nz (hone : kone g ≠ []) (z : Int) (hz : z ≠ 0) : kofInt g z ≠ [] := by
  intro h
  apply hone
  have e := ThreeNz.kofQ_mul g n hg hg1 (qI z) (invQ (qI z))
  have e3 : ThreeNz.kofQ g (qI z) = [] := h
  rw [e3, mul_invQ (qI z) (qI_ne z hz), PropScale.nil_kmul g n hg hg1] at e
  exact e.symm

theorem castZ_nz (hone : kone g ≠ []) (z : Int) (hz : z ≠ 0) : (castZ KR z).1 ≠ [] := by
  rw [← kofIntK_castZ g n hg hg1 z]
  exact int_nz g n hg hg1 hone z hz

/-- Fx at a point of K. -/
def fxK (E : WCurve) (x y : Kt g) : Kt g :=
  Tors9.fxT KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a4)

/-- Delta in K. -/
def deltaK (E : WCurve) : Kt g :=
  Tors9.deltaT KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6)

theorem s_zero (E : WCurve) (x y : Kt g) (hs : (Diag9K.sK g n hg hg1 E x y).1 = []) :
    Tors9.sT KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a3) = CRing.zero KR :=
  Subtype.ext hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **Fx /= 0 at a point of E with s = 0 when Delta /= 0.** -/
theorem fx_nz (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 = [])
    (hΔ : (deltaK g n hg hg1 E).1 ≠ []) : (fxK g n hg hg1 E x y).1 ≠ [] := by
  intro hf
  have e := Tors9.disc_tors KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6)
  have hf' : Tors9.fxT KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a4)
      = CRing.zero KR := Subtype.ext hf
  rw [Z3Aff6.on_curve g n hg hg1 E x y h, s_zero g n hg hg1 E x y hs, hf'] at e
  have e2 : CRing.mul KR (castZ KR (-64)) (Tors9.deltaT KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2)
      (kofIntK g n hg hg1 E.a3) (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6)) = CRing.zero KR :=
    e.trans (by lib_ring)
  exact MapsDiag.mul_nz g n hg hg1 hnf _ _ (castZ_nz g n hg hg1 hone (-64) (fun h => Int.noConfusion h)) hΔ
    (congrArg Subtype.val e2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **X3(P, P) = 0 on the curve when s = 0.** -/
theorem x3_tors_k (E : WCurve) (x y : Kt g) (h : evalK g (eqE E) [x.1, y.1, kone g] = [])
    (hs : (Diag9K.sK g n hg hg1 E x y).1 = []) :
    evalK g (LawTup9.tupX3 E) [x.1, y.1, kone g, x.1, y.1, kone g] = (CRing.zero KR).1 := by
  rw [LawTup9.evalX3 g n hg hg1 E x y x y]
  apply congrArg Subtype.val
  try rw [show LawTup9.aρ E 0 = E.a1 from rfl]
  try rw [show LawTup9.aρ E 1 = E.a2 from rfl]
  try rw [show LawTup9.aρ E 2 = E.a3 from rfl]
  try rw [show LawTup9.aρ E 3 = E.a4 from rfl]
  try rw [show LawTup9.aρ E 4 = E.a6 from rfl]
  rw [Diag9.x3_diag KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6), Z3Aff6.on_curve g n hg hg1 E x y h,
    Tors9.x3_tors KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6), s_zero g n hg hg1 E x y hs]
  generalize Tors9.phiT KR x (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) = p
  generalize (castZ KR 3) = c
  lib_ring

/-- **Z3(P, P) = 0 on the curve when s = 0.** -/
theorem z3_tors_k (E : WCurve) (x y : Kt g) (h : evalK g (eqE E) [x.1, y.1, kone g] = [])
    (hs : (Diag9K.sK g n hg hg1 E x y).1 = []) :
    evalK g (LawTup9.tupZ3 E) [x.1, y.1, kone g, x.1, y.1, kone g] = (CRing.zero KR).1 := by
  rw [Diag9K.z3_diag_k g n hg hg1 E x y h]
  apply congrArg Subtype.val
  rw [show Diag9K.sK g n hg hg1 E x y = CRing.zero KR from Subtype.ext hs]
  generalize (castZ KR 3) = c
  lib_ring

/-- The algebra behind y3_nz. -/
theorem y3_key (hnf : NF g) (hone : kone g ≠ []) (t q a b f : Kt g)
    (e : CRing.mul KR (castZ KR 2) t
      = CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR (-6)) (CRing.mul KR f (CRing.mul KR f f)))
          (CRing.mul KR a (CRing.zero KR))) (CRing.mul KR b (CRing.zero KR)))
    (hf : f.1 ≠ []) : (CRing.add KR t (CRing.mul KR q (CRing.zero KR))).1 ≠ [] := by
  intro hz
  have ht : t = CRing.zero KR := by
    have e1 : t = CRing.add KR t (CRing.mul KR q (CRing.zero KR)) := by lib_ring
    exact e1.trans (Subtype.ext hz)
  rw [ht] at e
  have e2 : CRing.mul KR (castZ KR (-6)) (CRing.mul KR f (CRing.mul KR f f)) = CRing.zero KR := by
    have e3 : CRing.mul KR (castZ KR (-6)) (CRing.mul KR f (CRing.mul KR f f))
        = CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR (-6)) (CRing.mul KR f (CRing.mul KR f f)))
          (CRing.mul KR a (CRing.zero KR))) (CRing.mul KR b (CRing.zero KR)) := by
      generalize (castZ KR (-6)) = c
      lib_ring
    rw [e3, ← e]
    generalize (castZ KR 2) = c
    lib_ring
  exact MapsDiag.mul_nz g n hg hg1 hnf _ _ (castZ_nz g n hg hg1 hone (-6) (fun h => Int.noConfusion h))
    (MapsDiag.mul_nz g n hg hg1 hnf _ _ hf (MapsDiag.mul_nz g n hg hg1 hnf _ _ hf hf)) (congrArg Subtype.val e2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **Y3(P, P) /= 0 on the curve when s = 0 and Fx /= 0.** -/
theorem y3_nz (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 = [])
    (hf : (fxK g n hg hg1 E x y).1 ≠ []) :
    evalK g (LawTup9.tupY3 E) [x.1, y.1, kone g, x.1, y.1, kone g] ≠ [] := by
  have e := Tors9.y3_tors KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6)
  rw [Z3Aff6.on_curve g n hg hg1 E x y h, s_zero g n hg hg1 E x y hs] at e
  rw [LawTup9.evalY3 g n hg hg1 E x y x y]
  try rw [show LawTup9.aρ E 0 = E.a1 from rfl]
  try rw [show LawTup9.aρ E 1 = E.a2 from rfl]
  try rw [show LawTup9.aρ E 2 = E.a3 from rfl]
  try rw [show LawTup9.aρ E 3 = E.a4 from rfl]
  try rw [show LawTup9.aρ E 4 = E.a6 from rfl]
  rw [Diag9.y3_diag KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6), Z3Aff6.on_curve g n hg hg1 E x y h]
  exact y3_key g n hg hg1 hnf hone _ _ _ _ _ e hf

/-- **The cover sends (P, P) to O when s = 0 and Delta /= 0 (a point of order two).** -/
theorem maps_tors (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 = [])
    (hΔ : (deltaK g n hg hg1 E).1 ≠ []) :
    MapsTo g (MapsAtO.cov E) (MapsDiag.dxs g x y) (OK g) := by
  have hf := fx_nz g n hg hg1 hnf hone E x y h hs hΔ
  have hy := y3_nz g n hg hg1 hnf hone E x y h hs hf
  have hp : PropK g (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] (MapsDiag.dxs g x y)) (OK g) := by
    show PropK g [evalK g (LawTup9.tupX3 E) [x.1, y.1, kone g, x.1, y.1, kone g],
      evalK g (LawTup9.tupY3 E) [x.1, y.1, kone g, x.1, y.1, kone g],
      evalK g (LawTup9.tupZ3 E) [x.1, y.1, kone g, x.1, y.1, kone g]] (OK g)
    rw [x3_tors_k g n hg hg1 E x y h hs, z3_tors_k g n hg hg1 E x y h hs]
    exact PropO.prop_O g n hg hg1 _
  refine ⟨⟨kone g, List.Mem.tail _ (List.Mem.head _), hone⟩,
    ⟨_, List.Mem.head _, ⟨evalK g (LawTup9.tupY3 E) (MapsDiag.dxs g x y), List.Mem.tail _ (List.Mem.head _), hy⟩⟩, ?_⟩
  intro tup htup hnz
  exact MapsAtO.mem2 (fun tup => NzK (valAt g tup (MapsDiag.dxs g x y)) →
      PropK g (valAt g tup (MapsDiag.dxs g x y)) (OK g)) _ _
    (fun _ => hp) (fun h6 => absurd h6 (MapsDiag.six_zero g n hg hg1 E x y)) tup htup hnz

end

end Tors9K

#print axioms Tors9K.qI_ne
#print axioms Tors9K.int_nz
#print axioms Tors9K.castZ_nz
#print axioms Tors9K.s_zero
#print axioms Tors9K.fx_nz
#print axioms Tors9K.x3_tors_k
#print axioms Tors9K.z3_tors_k
#print axioms Tors9K.y3_key
#print axioms Tors9K.y3_nz
#print axioms Tors9K.maps_tors

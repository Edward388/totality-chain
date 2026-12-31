/-
  T330 piece 3238. found/Pnp3238 -- H67 route (i), MagU piece MU3c-28b-6r16e: the loop bound from polynomial bounds.
  The one size assumption of cf_loopG7 (Pnp3236) follows from polynomial bounds on the state skeleton |st X cR Tl []|,
  the number of rounds jl z, the number of candidates |xs| and the point length Y: the bound polynomial is
  LB = PS + 4 (c0 + PJ (12 PA + 36 PY + 12)) (cf_loopG8).
    * LB, hB_of, cf_loopG8.
  CIC dependence: none.
-/
import found.Pnp3236
namespace Found.Pnp3238
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Owf215 (iterL)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh)
open Found.Pnp3208 (SShP)
open Found.Pnp3210 (BdT)
open Found.Pnp3213 (cf_loopG5)
open Found.Pnp3224
open Found.Pnp3236

/-- the loop length polynomial. -/
def LB (c0 : Nat) (PS PJ PA PY : PE) : PE :=
  .add PS (.mul (.c 4) (.add (.c c0) (.mul PJ (.add (.add (.mul (.c 12) PA) (.mul (.c 36) PY)) (.c 12)))))

theorem hB_of (A c0 J X Y : Nat) (n : Nat) (PS PJ PA PY : PE) (hS : A <= pe PS n) (hJ : J <= pe PJ n) (hA : X <= pe PA n)
    (hY : Y <= pe PY n) : A + 4 * (c0 + J * (12 * X + 36 * Y + 12)) <= pe (LB c0 PS PJ PA PY) n :=
  Nat.add_le_add hS (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.mul_le_mul hJ
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 12 hA) (Nat.mul_le_mul_left 36 hY)) 12)) c0))

/-- **the loop as one program from polynomial bounds on its inputs.** -/
theorem cf_loopG8 (hpN : Found.Pnp3035.NPinP) (R : List Bool -> Prop) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z))
    (hst : forall z, R z -> Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
      Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
      Exists fun pts : List (List Bool) =>
        x0 z = (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) pts) []) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP))))) /\ M <= gs.length /\ 0 < gs.length /\
        (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
        (forall y, List.Mem y pts -> pow2 y.length = T.length))
    (xsZ ysZ : List Bool -> List (List Bool)) (cRZ : List Bool -> List Bool) (YZ : List Bool -> Nat)
    (hx0 : forall z, R z -> x0 z = st (cList (fun x => x) (xsZ z)) (cRZ z) (enc (cList (fun x => x) (ysZ z)) [])
      (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))))
    (hY : forall z, R z -> forall y', List.Mem y' (ysZ z) -> y'.length <= YZ z)
    (PS PJ PA PY : PE)
    (hS : forall z, R z -> (st (cList (fun x => x) (xsZ z)) (cRZ z) (enc (cList (fun x => x) (ysZ z)) []) []).length <= pe PS z.length)
    (hJ : forall z, R z -> jl z <= pe PJ z.length) (hA : forall z, R z -> (xsZ z).length <= pe PA z.length)
    (hYb : forall z, R z -> YZ z <= pe PY z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl z) (x0 z)) :=
  cf_loopG7 hpN R Pt Bh2 hB2 cPt hPt x0 jf jl cx cj hjn (LB (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))).length PS PJ PA PY) hst xsZ ysZ cRZ YZ hx0 hY
    (fun z hz => hB_of _ _ _ _ _ z.length PS PJ PA PY (hS z hz) (hJ z hz) (hA z hz) (hYb z hz))

end Found.Pnp3238

#print axioms Found.Pnp3238.hB_of
#print axioms Found.Pnp3238.cf_loopG8

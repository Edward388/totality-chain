/-
  T330 piece 3168. found/Pnp3168 -- H67 route (i), MagU piece MU3c-28b-6p: the loop's query elements lie in the domain.
  A query element of the loop is enc (enc (enc (code y) cR) y') (enc x []) for the current value y, the context cR,
  a candidate y' and a seed x. When the point list y.2 is revL ps, the context is enc T c' with
  c' = enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))), the seed is tr m with m < |gs| and selS gs m codes a
  list, and the round input is in QIn, the element lies in D0 (d0_of: dropC_val, reG_val and rg_of). A loop state
  enc (enc (cList xs) c0) (enc (cList ys) []) whose elements all lie in D0 with the length bounds of the answer map
  satisfies the domain hypothesis hR of cf_loopG (hR_of).
    * d0_of, hR_of.
  CIC dependence: none.
-/
import found.Pnp3166
namespace Found.Pnp3168
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp1001 (RM)
open Found.Pnp3028 (CT)
open Found.Pnp3056 (KB)
open Found.Pnp3060 (inner inner_val)
open Found.Pnp3101 (candP2)
open Found.Pnp3108 (revL)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3164 (rg_of)
open Found.Pnp3166 (D0 QF DG)

/-- **a query element of the loop lies in the domain.** -/
theorem d0_of (y : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : y.2 = revL ps)
    (T y' : List Bool) (m n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool) (ws : List (List Bool))
    (hm : m < gs.length) (hs : selS gs m = cList (fun x => x) ws)
    (hq : QIn (enc (tr m) (stQ y' T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) ps))) :
    D0 (enc (enc (enc (cV (vc (CT (.list (.list .bool))) y)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y')
      (enc (tr m) [])) := by
  show Found.Pnp3162.RG (Found.Pnp3156.reG (Found.Pnp3111.dropC _))
  rw [Found.Pnp3111.dropC_val (P := .list .bool) y, hy]
  exact Eq.mpr (congrArg Found.Pnp3162.RG
    (Found.Pnp3156.reG_val T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) y' ps m))
    (rg_of m n L l hh gs rest y' T ps ws hm hs hq)

/-- **a loop state with its query elements in the domain satisfies the domain hypothesis.** -/
theorem hR_of (Pt : List Bool -> List Bool) (Cc Cc2 : List Bool -> Prop) (Bh Bh2 : PE)
    (xs ys : List (List Bool)) (c0 : List Bool) (hc : Cc (enc (cList (fun x => x) xs) c0))
    (hc2 : forall y, y ∈ ys -> Cc2 (enc c0 y))
    (hd : forall y, y ∈ ys -> forall x, x ∈ xs -> D0 (enc (enc c0 y) (enc x [])))
    (hk : forall y, y ∈ ys -> forall x, x ∈ xs ->
      (KB (Found.Pnp2676.HitL (QF (enc (enc c0 y) (enc x []))))).length <=
        pe Bh2 (enc (enc c0 y) (enc (cList (fun x => x) xs) [])).length)
    (hl : forall y, y ∈ ys -> (candP2 QF Pt (enc (enc (cList (fun x => x) xs) c0) (enc y []))).length <=
      pe Bh (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])).length) :
    RM (fun w => DG Cc2 Bh2 (inner w)) Cc (candP2 QF Pt) Bh
      (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])) :=
  ⟨enc (cList (fun x => x) xs) c0, ys, rfl, hc, fun y hy => by
    show DG Cc2 Bh2 (inner (enc (enc (cList (fun x => x) xs) c0) (enc y [])))
    rw [inner_val]
    exact ⟨enc c0 y, xs, rfl, hc2 y hy, hd y hy, hk y hy⟩, hl⟩

end Found.Pnp3168

#print axioms Found.Pnp3168.d0_of
#print axioms Found.Pnp3168.hR_of

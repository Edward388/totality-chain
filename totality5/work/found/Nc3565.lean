/-
  T330 generated piece Nc3565 (gen_noclock.py from found/Pnp3565, blocks with no clock of Pnp3585). found/Nc3565 -- H67 route (i), step 8f-5c-2: the final phase as three register programs and its output.
  Under NP_RM in P_RM (a theorem hypothesis, never an axiom) the prep map hPf of Pnp3562 on round states, the string
  scan hFs d of Pnp3557 and the output map hOq d z = [PrefL (fq d z)] are each one register program with a polynomial
  step bound (fin_progs, by rm_of_cf of Pnp3352). On a round state whose pair list is pairsOf f ps and whose current
  point is zs |d|, the output register of the decider holds the one bit PrefL of the gap argument's final query
  (out_val, out_rev).
    * hOq, cf_hOq, fin_progs, out_val, out_rev.
  CIC dependence: none.
-/
import found.Pnp3564
import found.Nc3554
import found.Pnp3585
import found.Nc3455
import found.Nc3563
namespace Found.Nc3565
set_option autoImplicit false
open Found.Pnp3 (PE)
open Found.Pnp20 (Ins revApp)
open Found.Owf219 (CompF)
open Found.Pnp3352 (CompRMD rm_of_cf)
open Found.Pnp3366 (foldS)
open Found.Pnp3436 (stT)
open Found.Pnp3379 (cSP)
open Found.Pnp3559 (fq)
open Found.Pnp3562 (hPf InR)

/-- the output map: the PrefL bit of the final query. -/
def hOq (dd z : List Bool) : List Bool := [Found.Pnp2761.PrefL (fq dd z)]

theorem cf_hOq (hp : Found.Pnp3035.NPinP) (dd : List Bool) : CompF Found.Pnp267.T (hOq dd) :=
  Found.Pnp3559.pref_bf hp dd

/-- **the three programs of the final phase.** -/
theorem fin_progs (hp : Found.Pnp3035.NPinP) (dd : List Bool) :
    (Exists fun FP : List Ins => Exists fun eP : PE => CompRMD InR FP eP hPf) /\
    (Exists fun FF : List Ins => Exists fun eF : PE => CompRMD (fun _ => True) FF eF (Found.Pnp3557.hFs dd)) /\
    (Exists fun FO : List Ins => Exists fun eO : PE => CompRMD Found.Pnp267.T FO eO (hOq dd)) :=
  ⟨rm_of_cf InR hPf (Found.Pnp3562.cf_hPf hp), rm_of_cf (fun _ => True) (Found.Pnp3557.hFs dd) (Found.Pnp3557.cf_hFs dd),
   rm_of_cf Found.Pnp267.T (hOq dd) (cf_hOq hp dd)⟩

/-- **the output on a gap-argument round state.** -/
theorem out_val (dd : List Bool) (c : Nat) (by_ it t : List Bool) (n L l hh : Nat) (f : List Bool -> Bool)
    (ps : List (List Bool)) :
    hOq dd (false :: foldS (Found.Pnp3557.hFs dd)
        (hPf (false :: stT c by_ (Found.Pnp625.zs dd.length) (cSP n L l hh (Found.Pnp2673.pairsOf f ps)) it t))
        (Found.Nc3455.srcF dd.length f)) =
      [Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f (ps ++ [Found.Pnp2640.firstD f
        (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) dd (Found.Pnp8.allBits dd.length)])) [] L)] := by
  unfold hOq
  rw [Found.Nc3563.end_query]

/-- **the output register holds that bit.** -/
theorem out_rev (dd : List Bool) (c : Nat) (by_ it t : List Bool) (n L l hh : Nat) (f : List Bool -> Bool)
    (ps : List (List Bool)) :
    revApp (hOq dd (false :: foldS (Found.Pnp3557.hFs dd)
        (hPf (false :: stT c by_ (Found.Pnp625.zs dd.length) (cSP n L l hh (Found.Pnp2673.pairsOf f ps)) it t))
        (Found.Nc3455.srcF dd.length f))) [] =
      [Found.Pnp2761.PrefL (Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f (ps ++ [Found.Pnp2640.firstD f
        (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) dd (Found.Pnp8.allBits dd.length)])) [] L)] := by
  rw [out_val]
  rfl

end Found.Nc3565

#print axioms Found.Nc3565.cf_hOq
#print axioms Found.Nc3565.fin_progs
#print axioms Found.Nc3565.out_val
#print axioms Found.Nc3565.out_rev

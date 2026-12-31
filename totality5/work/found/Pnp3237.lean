/-
  T330 piece 3237. found/Pnp3237 -- chain 3, step C3-7 s4 (TLA9f-18q): the seed-table program computes window 4's seed
  list over the polynomial field. For the prime field B = fpData m hp and a monic irreducible h ++ [1] of degree |h|,
  window 4's seed list seedG over ffPoly B h (AccFFPoly, AccSeedG) has the value list seedN of Pnp3146 with the element
  value list mapL qvN (vecs (values of allZN m) |h|) (seedG_ff, from vl_seedG and vl_qmapV), and the seed-table term
  seedE of Pnp3225 outputs exactly that list when its environment holds these parameters (seedE_ff).
    * seedG_ff, seedE_ff.
  CIC dependence: none.
-/
import found.Pnp3225
import lib.acc.AccFFPoly
import lib.FpData
namespace Found.Pnp3237
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_id)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3148 (qvN)
open Found.Pnp3152 (seedT elsT)
open Found.Pnp3212 (var_le vb_var)
open Found.Pnp3214 (decE decE_ok nat_le_code len_le_vc)
open Found.Pnp3215 (Mz PM pe_PM n_le_Mz add_le_Mz sq_le_Mz aqq_le_Mz lt_Mz dbl1_le_Mz Mz_le_W)
open Found.Pnp3218 (WT WTPE pe_WT le_WT)
open LibAccFqRounds (mapL)
open LibAccQElems (vecs)
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum
open Found.Pnp3116 (vl)
open Found.Pnp3225 (GE seedE seedE_out)

/-- **window 4's seed list over the polynomial field, as values.** -/
theorem seedG_ff (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (h : List (ZN (LibEulerCrit.k m)))
    (hI : ResField.Irr (LibFpData.fpData m hp).K (LibAccFFPoly.bField (LibFpData.fpData m hp)) h) (hh : 1 <= h.length)
    (e Bn t : Nat) :
    LibAccSeedG.seedG (LibAccFFPoly.ffPoly (LibFpData.fpData m hp) h hI hh) e Bn t (LibEulerCrit.k m) =
      Found.Pnp3146.seedN (LibEulerCrit.k m) (vl (LibEulerCrit.k m) h) (e + 1) Bn
        (mapL (qvN (LibEulerCrit.k m) (vl (LibEulerCrit.k m) h)) (vecs (mapL (fun a : ZN (LibEulerCrit.k m) => a.val) (allZN m)) h.length)) t :=
  (Found.Pnp3146.vl_seedG (LibEulerCrit.k m) (LibAccFFPoly.bField (LibFpData.fpData m hp)) h (LibAccFFPoly.decQ (LibFpData.fpData m hp) h)
    (LibAccFFPoly.qEls (LibFpData.fpData m hp) h) (e + 1) Bn t).trans
  (congrArg (fun els => Found.Pnp3146.seedN (LibEulerCrit.k m) (vl (LibEulerCrit.k m) h) (e + 1) Bn els t)
    (Found.Pnp3148.vl_qmapV (LibEulerCrit.k m) (LibAccFFPoly.bField (LibFpData.fpData m hp)) h (allZN m) h.length))

/-- **the seed-table program outputs window 4's seed list.** -/
theorem seedE_ff (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (h : List (ZN (LibEulerCrit.k m)))
    (hI : ResField.Irr (LibFpData.fpData m hp).K (LibAccFFPoly.bField (LibFpData.fpData m hp)) h) (hh : 1 <= h.length)
    (e Bn t g0 : Nat) (g : List Nat) (hv : vl (LibEulerCrit.k m) h = g0 :: g) (r : Env GE)
    (hpr : r.get (.s (.s .z)) = LibEulerCrit.k m + 1)
    (hng : r.get .z = mapMd (LibEulerCrit.k m + 1) (mulL (LibEulerCrit.k m) (g0 :: g))) (hd : r.get (.s (.s (.s .z))) = g.length + 1)
    (hE : r.get (.s .z) = mapL (fun a : ZN (LibEulerCrit.k m) => a.val) (allZN m)) (hn : r.get (.s (.s (.s (.s .z)))) = h.length)
    (he : r.get (.s (.s (.s (.s (.s .z))))) = e + 1) (hB : r.get (.s (.s (.s (.s (.s (.s .z)))))) = Bn)
    (ht : r.get (.s (.s (.s (.s (.s (.s (.s .z))))))) = t) :
    den seedE (decE GE (cV (envCode r))) = LibAccSeedG.seedG (LibAccFFPoly.ffPoly (LibFpData.fpData m hp) h hI hh) e Bn t (LibEulerCrit.k m) := by
  refine (seedE_out (LibEulerCrit.k m) g0 g r hpr hng hd).trans (Eq.trans ?_ (seedG_ff m hp h hI hh e Bn t).symm)
  rw [hE, hn, he, hB, ht, hv]
  exact rfl

end Found.Pnp3237

#print axioms Found.Pnp3237.seedG_ff
#print axioms Found.Pnp3237.seedE_ff

/-
  T330 piece 3270. found/Pnp3270 -- chain 3, step C3-7 s4 (SeedTwo-4): the seed-table program over the field with two
  elements. Pnp3237 with z2Data (Pnp3266) for fpData m: window 4's seed list seedG over ffPoly z2Data h has the value
  list seedN of Pnp3146 (seedG_ff2), and the seed-table term seedE outputs exactly that list (seedE_ff2).
    * seedG_ff2, seedE_ff2.
  CIC dependence: none.
-/
import found.Pnp3237
import found.Pnp3266
namespace Found.Pnp3270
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
theorem seedG_ff2 (h : List (ZN (1)))
    (hI : ResField.Irr (Found.Pnp3266.z2Data).K (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) h) (hh : 1 <= h.length)
    (e Bn t : Nat) :
    LibAccSeedG.seedG (LibAccFFPoly.ffPoly (Found.Pnp3266.z2Data) h hI hh) e Bn t (1) =
      Found.Pnp3146.seedN (1) (vl (1) h) (e + 1) Bn
        (mapL (qvN (1) (vl (1) h)) (vecs (mapL (fun a : ZN (1) => a.val) Found.Pnp3266.allZ1) h.length)) t :=
  (Found.Pnp3146.vl_seedG (1) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) h (LibAccFFPoly.decQ (Found.Pnp3266.z2Data) h)
    (LibAccFFPoly.qEls (Found.Pnp3266.z2Data) h) (e + 1) Bn t).trans
  (congrArg (fun els => Found.Pnp3146.seedN (1) (vl (1) h) (e + 1) Bn els t)
    (Found.Pnp3148.vl_qmapV (1) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) h Found.Pnp3266.allZ1 h.length))

/-- **the seed-table program outputs window 4's seed list.** -/
theorem seedE_ff2 (h : List (ZN (1)))
    (hI : ResField.Irr (Found.Pnp3266.z2Data).K (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) h) (hh : 1 <= h.length)
    (e Bn t g0 : Nat) (g : List Nat) (hv : vl (1) h = g0 :: g) (r : Env GE)
    (hpr : r.get (.s (.s .z)) = 1 + 1)
    (hng : r.get .z = mapMd (1 + 1) (mulL (1) (g0 :: g))) (hd : r.get (.s (.s (.s .z))) = g.length + 1)
    (hE : r.get (.s .z) = mapL (fun a : ZN (1) => a.val) Found.Pnp3266.allZ1) (hn : r.get (.s (.s (.s (.s .z)))) = h.length)
    (he : r.get (.s (.s (.s (.s (.s .z))))) = e + 1) (hB : r.get (.s (.s (.s (.s (.s (.s .z)))))) = Bn)
    (ht : r.get (.s (.s (.s (.s (.s (.s (.s .z))))))) = t) :
    den seedE (decE GE (cV (envCode r))) = LibAccSeedG.seedG (LibAccFFPoly.ffPoly (Found.Pnp3266.z2Data) h hI hh) e Bn t (1) := by
  refine (seedE_out (1) g0 g r hpr hng hd).trans (Eq.trans ?_ (seedG_ff2 h hI hh e Bn t).symm)
  rw [hE, hn, he, hB, ht, hv]
  exact rfl

end Found.Pnp3270

#print axioms Found.Pnp3270.seedG_ff2
#print axioms Found.Pnp3270.seedE_ff2

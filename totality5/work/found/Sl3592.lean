/-
  T330 generated piece Sl3592 (gen_seedless.py from found/Pnp3592, seedless count of Pnp3613/Pnp3614). found/Sl3592 -- H67 route (i), step 8f-6n: the final query with the default point read from the state.
  The final query hOq dd (Pnp3565) of the decider uses the default point dd when the scan found no disagreement.
  fqZ and hOqZ read it as the all-zero point of the length of the current point, so on the end states of length k they
  are fq (zs k) and hOq (zs k) (fqZ_eq, hOqZ_eq). Under NPinP (a hypothesis), hOqZ is computed on every string by one
  function independent of k (cf_hOqZ), and a program for it computes hOq (zs k) on the domain of states of length k
  for every k (comp_finZ).
    * fqZ, hOqZ, fqZ_eq, hOqZ_eq, cf_fqZ, pref_bfZ, cf_hOqZ, comp_finZ.
  CIC dependence: none.
-/
import found.Sl3591
import found.Sl3565
import found.Pnp3614
namespace Found.Sl3592
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp1010 (BF cf_sel)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2181 (fldT cf_fldT)
open Found.Sl3385 (fS cf_fS)
open Found.Sl3559 (qq ptF btF fq)
open Found.Sl3565 (hOq)
open Found.Sl3591 (ScanIn)
open Found.Pnp3352 (CompRMD)
open Found.Pnp20 (Ins)
open Found.Pnp625 (zs zsF)

/-- the final query with the default point read from the state. -/
def fqZ (z : List Bool) : List Bool := fq (zsF (fS 1 z)) z
/-- **the final answer with the default point read from the state.** -/
def hOqZ (z : List Bool) : List Bool := [Found.Pnp2761.PrefL (fqZ z)]

theorem fqZ_eq (k : Nat) (z : List Bool) (h : ScanIn k z) : fqZ z = fq (zs k) z := by
  show fq (zsF (fS 1 z)) z = fq (zs k) z
  rw [Found.Pnp625.zsF_val]
  exact congrArg (fun d => fq (zs d) z) h

theorem hOqZ_eq (k : Nat) (z : List Bool) (h : ScanIn k z) : hOqZ z = hOq (zs k) z := by
  show [Found.Pnp2761.PrefL (fqZ z)] = [Found.Pnp2761.PrefL (fq (zs k) z)]
  rw [fqZ_eq k z h]

theorem cf_fqZ : CompF Found.Pnp267.T fqZ := by
  have m := fun (i : Nat) => cf_mono (fun _ => True) Found.Pnp267.T (fS i) (cf_fS i) (fun _ _ => True.intro)
  have cq := fun (k : Nat) => Found.Pnp3127.cf_c (fS 6) (fldT k) (m 6) (cf_fldT k)
  have c0 : CompF Found.Pnp267.T (fun _ => tr 0) := Found.Pnp271.cf_const _ (tr 0)
  have cF2 := cf_lenOf _ (fS 2) (m 2)
  have cZ : CompF Found.Pnp267.T (fun z => zsF (fS 1 z)) :=
    cf_comp Found.Pnp267.T (fun _ => True) (fS 1) zsF (m 1) Found.Pnp625.cf_zsF (fun _ _ => True.intro)
  have cP : CompF Found.Pnp267.T (fun z => ptF (zsF (fS 1 z)) z) :=
    cf_sel _ (fun z => zsF (fS 1 z)) (fS 3) (fun z => (fS 2 z).length) (fun _ => 0) cZ (m 3) cF2 c0
  have cB : CompF Found.Pnp267.T btF :=
    cf_sel _ (fS 5) (fS 4) (fun z => (fS 2 z).length) (fun _ => 0) (m 5) (m 4) cF2 c0
  have cN := Found.Owf222.cf_nil Found.Pnp267.T
  have cE : CompF Found.Pnp267.T (fun z => enc (enc (ptF (zsF (fS 1 z)) z) (btF z)) []) :=
    cf_cons2 _ _ _ (cf_cons2 _ _ _ cP cB) cN
  have cA : CompF Found.Pnp267.T (fun z => qq 3 z ++ enc (enc (ptF (zsF (fS 1 z)) z) (btF z)) []) :=
    Found.Owf274.cf_app2 _ _ _ (cq 3) cE
  have c2 : CompF Found.Pnp267.T (fun z => true :: qq 2 z) := Found.Pnp2946.cf_cons1 _ (cq 2)
  exact cf_cons2 _ _ _ (cq 1) (cf_cons2 _ _ _ (cf_cons2 _ _ _ (cq 0) (cf_cons2 _ _ _ (cq 1) (cf_cons2 _ _ _ c2 cA)))
    (cf_cons2 _ _ _ cN cN))

theorem pref_bfZ (hp : Found.Pnp3035.NPinP) : BF Found.Pnp267.T (fun z => Found.Pnp2761.PrefL (fqZ z)) :=
  match hp Found.Pnp2761.PrefL Found.Pnp2761.np_PrefL with
  | ⟨D, e, hD⟩ => Found.Pnp1062.bf_dec Found.Pnp2761.PrefL D e hD fqZ cf_fqZ

/-- **under NPinP the final answer with the default point read from the state is computed.** -/
theorem cf_hOqZ (hp : Found.Pnp3035.NPinP) : CompF Found.Pnp267.T hOqZ := pref_bfZ hp

/-- **one program for hOqZ computes hOq (zs k) on the states of length k.** -/
theorem comp_finZ (FO : List Ins) (e : Found.Pnp3.PE) (c : CompRMD Found.Pnp267.T FO e hOqZ) (k : Nat)
    (hT : forall z, ScanIn k z -> Found.Pnp267.T z) : CompRMD (ScanIn k) FO e (hOq (zs k)) := fun z hz =>
  match c z (hT z hz) with
  | Exists.intro N (Exists.intro y (And.intro hN (And.intro hr (And.intro hin hy)))) =>
    Exists.intro N (Exists.intro y (And.intro hN (And.intro hr (And.intro hin (hy.trans (hOqZ_eq k z hz))))))

end Found.Sl3592

#print axioms Found.Sl3592.fqZ_eq
#print axioms Found.Sl3592.hOqZ_eq
#print axioms Found.Sl3592.cf_fqZ
#print axioms Found.Sl3592.pref_bfZ
#print axioms Found.Sl3592.cf_hOqZ
#print axioms Found.Sl3592.comp_finZ

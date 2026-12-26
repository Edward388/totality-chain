/-
  T330 piece 3047. found/Pnp3047 -- H67 route (i), MagU piece MU2c5: a term with polynomial value bounds is computed by a
  register program. If every value inside tm stays below pe QW |z| (VB) and the environment code is at most pe QE |z|,
  then its step count is at most cbd W tm = pe (comp (cpe tm) QW) |z| (cst_of_VB, Pnp3018/3019) and its computed size is
  at most the environment plus bdep tm (2W + 2) (tsz_of_VB, Pnp3001); one polynomial qVB bounds both (cst_qVB,
  tsz_qVB), so tl_compT (Pnp2985) gives a CompF program (cf_of_VB). For one round (roundT) the value bound is
  vb_roundT (Pnp3045), so the round is a CompF program under those bounds (cf_roundT).
    * qVB, cst_qVB, tsz_qVB, cf_of_VB, cf_roundT.
  CIC dependence: none.
-/
import found.Pnp3045
import found.Pnp3019
namespace Found.Pnp3047
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp2971 (cst)
open Found.Pnp2985 (tsz tl_compT)
open Found.Pnp3 (PE pe comp pe_comp)
open Found.Owf219 (CompF)
open Found.Pnp3001 (VB bdep tsz_of_VB)
open Found.Pnp3018 (cbd cst_of_VB)
open Found.Pnp3019 (cpe cbd_pe)
open Found.Pnp3028 (CT)
open Found.Pnp3041 (CQ)
open Found.Pnp3043 (Bd)
open Found.Pnp3045 (LenOk vb_roundT)
open Found.Pnp3033 (roundT)

/-- one polynomial for the step count and the computed size. -/
def qVB {G : List Ty} {t : Ty} (tm : Tm G t) (QW QE : PE) : PE :=
  .add QW (.add (comp (cpe tm) QW) (.add QE (.mul (.c (bdep tm)) (.add (.add QW QW) (.c 2)))))

theorem cst_qVB {G : List Ty} {t : Ty} (tm : Tm G t) (QW QE : PE) (r : Env G) (n : Nat) (h : VB (pe QW n) tm r) :
    cst tm r <= pe (qVB tm QW QE) n :=
  Nat.le_trans (cst_of_VB _ tm r h)
    (Nat.le_trans (Nat.le_of_eq ((cbd_pe (pe QW n) tm).symm.trans (pe_comp QW n (cpe tm)).symm))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

theorem tsz_qVB {G : List Ty} {t : Ty} (tm : Tm G t) (QW QE : PE) (r : Env G) (n : Nat) (h : VB (pe QW n) tm r)
    (he : (cV (envCode r)).length <= pe QE n) : tsz tm r <= pe (qVB tm QW QE) n :=
  tsz_of_VB (pe QW n) tm r _ (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.add_le_add_right he _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))) h

/-- **a term with polynomial value bounds is a CompF program.** -/
theorem cf_of_VB {G : List Ty} {t : Ty} (tm : Tm G t) (R : List Bool -> Prop) (X : List Bool -> List Bool)
    (rho : List Bool -> Env G) (QW QE : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (hV : forall z, R z -> VB (pe QW z.length) tm (rho z))
    (hE : forall z, R z -> (cV (envCode (rho z))).length <= pe QE z.length) :
    CompF R (fun z => cV (vc t (den tm (rho z)))) :=
  tl_compT tm R X rho (qVB tm QW QE) cX hX (fun z hz => cst_qVB tm QW QE (rho z) z.length (hV z hz))
    (fun z hz => tsz_qVB tm QW QE (rho z) z.length (hV z hz) (hE z hz))

/-- **one round is a CompF program** when its values stay below pe QW |z| (M = pe QM |z|). -/
theorem cf_roundT {G : List Ty} {T : Ty} (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T)))
    (R : List Bool -> Prop) (X : List Bool -> List Bool) (rho : List Bool -> Env G) (QW QM QE : PE)
    (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (hy : forall z, R z -> VB (pe QW z.length) y0 (rho z)) (hy0 : forall z, R z -> Bd (pe QW z.length) (pe QM z.length) (den y0 (rho z)))
    (hc : forall z, R z -> VB (pe QW z.length) cands (rho z)) (hq : forall z, R z -> CQ (pe QW z.length) (den cands (rho z)))
    (hlen : forall z, R z -> LenOk (pe QM z.length) (den cands (rho z)))
    (h8 : forall z, R z -> 8 <= pe QW z.length) (hM : forall z, R z -> 6 * pe QM z.length + 2 <= pe QW z.length)
    (hE : forall z, R z -> (cV (envCode (rho z))).length <= pe QE z.length) :
    CompF R (fun z => cV (vc (CT T) (den (roundT y0 cands) (rho z)))) :=
  cf_of_VB (roundT y0 cands) R X rho QW QE cX hX
    (fun z hz => vb_roundT (pe QW z.length) (pe QM z.length) y0 cands (rho z) (hy z hz) (hy0 z hz) (hc z hz) (hq z hz)
      (hlen z hz) (h8 z hz) (hM z hz)) hE

end Found.Pnp3047

#print axioms Found.Pnp3047.cst_qVB
#print axioms Found.Pnp3047.tsz_qVB
#print axioms Found.Pnp3047.cf_of_VB
#print axioms Found.Pnp3047.cf_roundT

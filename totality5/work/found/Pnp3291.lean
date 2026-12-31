/-
  T330 piece 3291. found/Pnp3291 -- H67 route (i), MagU piece U3c-5b: the goodness input of a round by one program.
  The third part of window 4's round query context ctxQ (Pnp3122) is the goodness input gIn of Pnp3261: the points
  of the round with their table bits, after the unary n + 1 and L. So reading that part of ctxF (Pnp3147),
  gInF = fET o sET o sET o ctxF, is one program on the round inputs QIn (cf_gInF), and when every point indexes inside
  the table its value is gIn n L (bit of T) (ps, y) (gInF_val). Composed with the goodness test goodT (Pnp3263) this
  is a Boolean program under NPinP (bf_goodR) that is true exactly when Ec f (RW n L L) (ps ++ [y]) <= 1 (goodR_iff).
    * gInF, cf_gInF, gInF_val, bf_goodR, goodR_iff.
  CIC dependence: none.
-/
import found.Pnp3147
import found.Pnp3263
namespace Found.Pnp3291
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1010 (BF)
open Found.Pnp3127 (cf_c InT)
open Found.Pnp3129 (LenT)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn ctxF cf_ctxF ctxF_val)

/-- the goodness input read from the round context. -/
def gInF (z : List Bool) : List Bool := fET (sET (sET (ctxF z)))

theorem cf_gInF : CompF QIn gInF :=
  cf_comp QIn (fun _ => True) ctxF (fun w => fET (sET (sET w))) cf_ctxF
    (cf_c (fun w => sET (sET w)) fET (cf_c sET sET cf_sET cf_sET) cf_fET) (fun _ _ => True.intro)

theorem gInF_val (m n L l : Nat) (c'' y T : List Bool) (ps : List (List Bool)) (hL : LenT T.length (ps ++ [y]))
    (hI : InT T (ps ++ [y])) :
    gInF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) =
      Found.Pnp3261.gIn n L (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) (ps, y) := by
  unfold gInF
  rw [ctxF_val m n L l c'' y T ps hL hI]
  unfold Found.Pnp3122.ctxQ Found.Pnp3122.ctx
  rw [sET_enc, sET_enc, fET_enc]
  rfl

/-- **under NPinP the goodness of a round's points is a Boolean program.** -/
theorem bf_goodR (hp : Found.Pnp3035.NPinP) : BF QIn (fun z => Found.Pnp3263.goodT (gInF z)) :=
  cf_comp QIn Found.Pnp267.T gInF (fun w => [Found.Pnp3263.goodT w]) cf_gInF (Found.Pnp3263.bf_goodT hp)
    (fun _ _ => True.intro)

theorem goodR_iff (m n L l : Nat) (c'' y T : List Bool) (ps : List (List Bool)) (hL : LenT T.length (ps ++ [y]))
    (hI : InT T (ps ++ [y])) :
    Found.Pnp3263.goodT (gInF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps))) = true <->
      Found.Pnp2641.Ec (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) (Found.Pnp2665.RW n L L) (ps ++ [y]) <= 1 := by
  rw [gInF_val m n L l c'' y T ps hL hI]
  exact Found.Pnp3263.goodT_iff n L _ (ps, y)

end Found.Pnp3291

#print axioms Found.Pnp3291.cf_gInF
#print axioms Found.Pnp3291.gInF_val
#print axioms Found.Pnp3291.bf_goodR
#print axioms Found.Pnp3291.goodR_iff

/-
  lang/NFQuot — ℤ[y]/(f) as a commutative ring for monic f (tool F5 of NFDom), via QuotRing with the canonical
  representative pr x = x mod f (reduce). For IrrQ f it has no zero divisors (NFDom.dom), and equality is decidable.
    pr, cf_eq, pr_small_cf      pr x = x mod f; coefficients of x = y + W f; pr x vanishes from deg f
    P1, P2, pr_small            x ≡ pr x; x ≡ y ⇒ pr x = pr y; pr x = x when x vanishes from deg f
    qd, R                       the data and the ring ℤ[y]/(f)
    zin_peq, zin_of_mk, mk_of_zin   class zero ⇔ ZeroIn
    nozd, decEqQ                no zero divisors; decidable equality
  Lean 4 core plus lang/NFDom, lang/QuotRing; proofs by hand (lib_ring), no axioms.
-/
import lang.NFDom
import lang.QuotRing

namespace NFQuot

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 ZPRed3 ZPMod GalFin ZPRing PDiv NFBez CycAut QuotRing

/-- x mod f. -/
def pr (f : ZP) (x : T) : T := nz (reduce f x.1)

theorem cf_eq (f : ZP) (x y Q : T) (h : x = polyR.add y (polyR.mul Q (nz f))) (i : Nat) :
    cf x.1 i = cf y.1 i + cf (mulZ Q.1 f) i :=
  (congrArg (fun t : T => cf t.1 i) h).trans ((cfA _ _ i).trans (congrArg (fun z => cf y.1 i + z)
    ((cfM _ _ i).trans ((mul_comm_cf _ _ i).trans ((mul_congr_l Q.1 _ _ (cf_nz f) i).trans (mul_comm_cf _ _ i))))))

theorem pr_small_cf (f : ZP) (x : T) (i : Nat) : cf (pr f x).1 (i + degZ f) = 0 :=
  (cf_nz _ _).trans (reduce_small f x.1 i)

theorem P1 (f : ZP) (hmon : Monic f) (x : T) :
    Exists fun Q : T => x = polyR.add (pr f x) (polyR.mul Q (nz f)) :=
  match reduce_congr f hmon x.1 with
  | ⟨q, hq⟩ => ⟨nz q, (nz_val x).symm.trans ((nz_peq _ _ (fun i => (hq i).trans (cf_addZ _ _ i).symm)).trans
      ((nz_add _ _).trans (congrArg (polyR.add _) (nz_mul q f))))⟩

theorem P2 (f : ZP) (hmon : Monic f) (x y W : T) (h : x = polyR.add y (polyR.mul W (nz f))) : pr f x = pr f y :=
  match P1 f hmon x, P1 f hmon y with
  | ⟨Qx, hx⟩, ⟨Qy, hy⟩ =>
    have hR : pr f x = polyR.add (pr f y) (polyR.mul (polyR.add W (polyR.add Qy (polyR.neg Qx))) (nz f)) :=
      calc pr f x = polyR.add (polyR.add (pr f x) (polyR.mul Qx (nz f))) (polyR.neg (polyR.mul Qx (nz f))) := by lib_ring
        _ = polyR.add x (polyR.neg (polyR.mul Qx (nz f))) := by rw [← hx]
        _ = polyR.add (polyR.add y (polyR.mul W (nz f))) (polyR.neg (polyR.mul Qx (nz f))) := by rw [← h]
        _ = polyR.add (polyR.add (polyR.add (pr f y) (polyR.mul Qy (nz f))) (polyR.mul W (nz f)))
              (polyR.neg (polyR.mul Qx (nz f))) := by rw [← hy]
        _ = _ := by lib_ring
    have hz := NFDom.small_zero f hmon _ (fun i => by
      have e := cf_eq f _ _ _ hR (i + degZ f)
      rw [pr_small_cf, pr_small_cf] at e
      exact (by lib_int : cf (mulZ (polyR.add W (polyR.add Qy (polyR.neg Qx))).1 f) (i + degZ f)
          = -(0 - (0 + cf (mulZ (polyR.add W (polyR.add Qy (polyR.neg Qx))).1 f) (i + degZ f)))).trans
        (by rw [← e]; lib_int))
    eqT _ _ fun i => (cf_eq f _ _ _ hR i).trans (by rw [hz i]; lib_int)

/-- pr x = x when x vanishes from index deg f. -/
theorem pr_small (f : ZP) (hmon : Monic f) (x : T) (hx : ∀ i, cf x.1 (i + degZ f) = 0) : pr f x = x :=
  match P1 f hmon x with
  | ⟨Q, hQ⟩ =>
    have hz := NFDom.small_zero f hmon Q.1 (fun i => by
      have e := cf_eq f _ _ _ hQ (i + degZ f)
      rw [hx, pr_small_cf] at e
      exact (by lib_int : cf (mulZ Q.1 f) (i + degZ f) = 0 + cf (mulZ Q.1 f) (i + degZ f)).trans e.symm)
    eqT _ _ fun i => by
      rw [cf_eq f _ _ _ hQ i, hz i]
      lib_int

/-- the data of ℤ[y]/(f). -/
def qd (f : ZP) (hmon : Monic f) : QData polyR where
  F := nz f
  pr := pr f
  P1 := P1 f hmon
  P2 := P2 f hmon

/-- **ℤ[y]/(f)**. -/
def R (f : ZP) (hmon : Monic f) : DetChain.CRing (Qt polyR (qd f hmon)) := qring polyR (qd f hmon)

theorem zin_peq (f : ZP) (hmon : Monic f) (p p' : ZP) (h : PEq p p') (hz : ZeroIn f p) : ZeroIn f p' :=
  match zero_dvd f p hmon hz with
  | ⟨q, hq⟩ => DvdZero.dvd_zero f p' hmon q (fun i => (h i).symm.trans (hq i))

theorem zin_of_mk (f : ZP) (hmon : Monic f) (x : T) (h : mk polyR (qd f hmon) x = qzero polyR (qd f hmon)) :
    ZeroIn f x.1 := fun i =>
  (cf_nz (reduce f x.1) i).symm.trans (congrArg (fun t : T => cf t.1 i) (congrArg Subtype.val h))

theorem mk_of_zin (f : ZP) (hmon : Monic f) (x : T) (h : ZeroIn f x.1) :
    mk polyR (qd f hmon) x = qzero polyR (qd f hmon) :=
  QuotRing.ext polyR (qd f hmon) _ _ (eqT _ _ fun i => (cf_nz _ i).trans ((h i).trans (cf_nz [] i).symm))

/-- **ℤ[y]/(f) has no zero divisors** for IrrQ f. -/
theorem nozd (f : ZP) (hmon : Monic f) (hirr : IrrQ f) (n : Nat) (hfv : VanAbove f (n + 1)) (hft : cf f (n + 1) = 1) :
    DetChain.NoZD (R f hmon) := fun a b h =>
  have hz : ZeroIn f (mulZ a.1.1 b.1.1) :=
    zin_peq f hmon _ _ (cf_trim _) (zin_of_mk f hmon (polyR.mul a.1 b.1) h)
  match NFDom.dom f hirr hmon n hfv hft a.1.1 b.1.1 hz with
  | Or.inl ha => Or.inl ((mk_self polyR (qd f hmon) a).symm.trans (mk_of_zin f hmon a.1 ha))
  | Or.inr hb => Or.inr ((mk_self polyR (qd f hmon) b).symm.trans (mk_of_zin f hmon b.1 hb))

/-- decidable equality in ℤ[y]/(f). -/
def decEqQ (f : ZP) (hmon : Monic f) : DecidableEq (Qt polyR (qd f hmon)) := fun a b =>
  match decEq a.1.1 b.1.1 with
  | isTrue h => isTrue (QuotRing.ext polyR (qd f hmon) a b (ZPRing.ext a.1 b.1 h))
  | isFalse h => isFalse (fun e => h (congrArg (fun z : Qt polyR (qd f hmon) => z.1.1) e))

end NFQuot

#print axioms NFQuot.pr
#print axioms NFQuot.cf_eq
#print axioms NFQuot.pr_small_cf
#print axioms NFQuot.P1
#print axioms NFQuot.P2
#print axioms NFQuot.pr_small
#print axioms NFQuot.qd
#print axioms NFQuot.R
#print axioms NFQuot.zin_peq
#print axioms NFQuot.zin_of_mk
#print axioms NFQuot.mk_of_zin
#print axioms NFQuot.nozd
#print axioms NFQuot.decEqQ

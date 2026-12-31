/-
  T330 piece 3262. found/Pnp3262 -- chain 3, step C3-7 s4 (TLA9f-18t-5): the value of the front program on padded
  inputs. FP w = code of den frontT (decE GI (sET w)) is one register program on RSFP (cf_frontP of Pnp3255). For the
  front environment r (E' = vl q (allZN m), p = q + 1, n' >= 1, e' = e + 1) and a pad of length at least padNeed
  (Pnp3260), w = enc pad (code r) is in the domain and FP w is the code of the seed table seedG over an irreducible
  polynomial h of the field F_q found by the search (front_padded, from front_ok of Pnp3241).
    * FP, cf_FP, FP_enc, front_padded.
  CIC dependence: none.
-/
import found.Pnp3260
namespace Found.Pnp3262
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp3214 (decE decE_ok)
open Found.Pnp3116 (vl)
open Found.Pnp3240 (GI frontT)
open Found.Pnp3255 (RSFP)
open Found.Pnp3259 (EW)
open Found.Pnp3260 (padNeed)

/-- the front program on padded inputs. -/
def FP (w : List Bool) : List Bool := cV (vc (.list (.list (.list .nat))) (den frontT (decE GI (sET w))))

theorem cf_FP : CompF RSFP FP := Found.Pnp3255.cf_frontP

theorem FP_enc (pad : List Bool) (r : Env GI) : FP (enc pad (cV (envCode r))) = cV (vc (.list (.list (.list .nat))) (den frontT r)) := by
  unfold FP
  rw [sET_enc, decE_ok]

/-- **on a padded front input the program is in its domain and outputs the code of the seed table.** -/
theorem front_padded (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI) (pad : List Bool) (X N e : Nat)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z)))) (he : r.get (.s (.s (.s .z))) = e + 1)
    (hX : Nat.le (LibEulerCrit.k m + 1) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hN1 : Nat.le (LibEulerCrit.k m + 1) N) (hN2 : Nat.le (r.get (.s (.s .z))) N)
    (hpad : Nat.le (padNeed (LibEulerCrit.k m + 1) (r.get (.s (.s .z))) (r.get (.s (.s (.s (.s (.s .z)))))) (EW X N)) pad.length) :
    RSFP (enc pad (cV (envCode r))) /\
    Exists fun h : List (LibMod.ZN (LibEulerCrit.k m)) =>
    Exists fun hI : ResField.Irr (LibFpData.fpData m hp).K (LibAccFFPoly.bField (LibFpData.fpData m hp)) h =>
    Exists fun hh : 1 <= h.length =>
      FP (enc pad (cV (envCode r))) = cV (vc (.list (.list (.list .nat)))
        (LibAccSeedG.seedG (LibAccFFPoly.ffPoly (LibFpData.fpData m hp) h hI hh) e
          (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z)))))) (LibEulerCrit.k m))) := by
  refine ⟨Found.Pnp3260.rsfp_pad m hp r pad X N hE hpv hn hX h2 h3 h4 h5 hN1 hN2 hpad, ?_⟩
  have ⟨h, hI, hh, hv⟩ := Found.Pnp3241.front_ok m hp r e hE hpv hn he
  refine ⟨h, hI, hh, ?_⟩
  rw [FP_enc, hv]

end Found.Pnp3262

#print axioms Found.Pnp3262.cf_FP
#print axioms Found.Pnp3262.FP_enc
#print axioms Found.Pnp3262.front_padded

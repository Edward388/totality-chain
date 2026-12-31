/-
  T330 piece 3284. found/Pnp3284 -- chain 3, step C3-7 s4 (18t-7c-4): the seed list of one prime as a program. The pad
  need not be computed: FP accepts every pad of length at least padNeed, so the pad can be a long part of the (padded)
  input. If on R the pad program pz gives such a pad and q + 1, e + 1, B, t are given in unary (at most |z|) with q + 1
  prime, then z |-> FP (enc (pz z) (code of envQ q e B t)) is one program on R and its value is the code of a seed list
  V with SeedOK e B t V q (cf_seedQ, from cf_frontIn of Pnp3282, cf_FP of Pnp3262 and front_seedOKQ of Pnp3276).
    * cf_seedQ.
  CIC dependence: none.
-/
import found.Pnp3282
namespace Found.Pnp3284
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF cf_comp)
open Found.Pnp3255 (RSFP)
open Found.Pnp3259 (EW)
open Found.Pnp3260 (padNeed)
open Found.Pnp3262 (FP cf_FP)
open Found.Pnp3276 (envQ front_seedOKQ)

/-- **the seed list of one prime is one program, and it meets SeedOK.** -/
theorem cf_seedQ (R : List Bool -> Prop) (pz : List Bool -> List Bool) (cp : CompF R pz) (qz ez Bz tz Xz Nz : List Bool -> Nat)
    (cq : CompF R (fun z => tr (qz z + 1))) (ce : CompF R (fun z => tr (ez z + 1)))
    (cB : CompF R (fun z => tr (Bz z))) (ct : CompF R (fun z => tr (tz z)))
    (hq : forall z, R z -> qz z + 1 <= z.length) (he : forall z, R z -> ez z + 1 <= z.length)
    (hB : forall z, R z -> Bz z <= z.length) (ht : forall z, R z -> tz z <= z.length)
    (hpr : forall z, R z -> 1 <= qz z /\ LibZp.Prime1 (qz z))
    (hX : forall z, R z -> Nat.le (qz z + 1) (Xz z)) (h2 : forall z, R z -> Nat.le (ez z + 1) (Xz z))
    (h4 : forall z, R z -> Nat.le (Bz z) (Xz z)) (h5 : forall z, R z -> Nat.le (tz z) (Xz z))
    (hN1 : forall z, R z -> Nat.le (qz z + 1) (Nz z)) (hN2 : forall z, R z -> Nat.le (ez z + 1) (Nz z))
    (hpad : forall z, R z -> Nat.le (padNeed (qz z + 1) (ez z + 1) (tz z) (EW (Xz z) (Nz z))) (pz z).length) :
    CompF R (fun z => FP (enc (pz z) (cV (envCode (envQ (qz z) (ez z) (Bz z) (tz z)))))) /\
    forall z, R z -> Exists fun V : List (List (List Nat)) =>
      FP (enc (pz z) (cV (envCode (envQ (qz z) (ez z) (Bz z) (tz z))))) = cV (vc (.list (.list (.list .nat))) V) /\
      LibAccMixedSeeds.SeedOK (ez z) (Bz z) (tz z) V (qz z) := by
  have ok := fun z (hz : R z) => front_seedOKQ (qz z) (ez z) (Bz z) (tz z) (pz z) (Xz z) (Nz z) (hpr z hz)
    (hX z hz) (h2 z hz) (h4 z hz) (h5 z hz) (hN1 z hz) (hN2 z hz) (hpad z hz)
  refine ⟨?_, fun z hz => (ok z hz).2⟩
  exact cf_comp R RSFP _ FP (Found.Pnp3282.cf_frontIn R pz cp qz ez Bz tz cq ce cB ct hq he hB ht) cf_FP
    (fun z hz => (ok z hz).1)

end Found.Pnp3284

#print axioms Found.Pnp3284.cf_seedQ

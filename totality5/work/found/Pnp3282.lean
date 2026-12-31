/-
  T330 piece 3282. found/Pnp3282 -- chain 3, step C3-7 s4 (18t-7c-3): the front input as a program. The code of the
  front environment envQ q e B t (Pnp3276) is enc (code of rng (q + 1)) (enc (code q + 1) (enc (code e + 1)
  (enc (code e + 1) (enc (code B) (enc (code t) NIL))))) (envQ_code). When q + 1, e + 1, B, t are given in unary and
  are at most |z|, this code is one program (cf_envQ, from cf_rngC of Pnp3280 and cf_vcN of Pnp3278), and so is the
  front input enc pad (code) for any pad program (cf_frontIn).
    * envQ_code, cf_envQ, cf_frontIn.
  CIC dependence: none.
-/
import found.Pnp3280
import found.Pnp3276
namespace Found.Pnp3282
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf219 (CompF cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp3276 (envQ)

theorem envQ_code (q e B t : Nat) : cV (envCode (envQ q e B t)) =
    enc (cV (vcL vcN (LibSum.rng (q + 1)))) (enc (cV (vcN (q + 1))) (enc (cV (vcN (e + 1)))
      (enc (cV (vcN (e + 1))) (enc (cV (vcN B)) (enc (cV (vcN t)) NIL))))) := rfl

/-- **the front environment code is one program.** -/
theorem cf_envQ (R : List Bool -> Prop) (qz ez Bz tz : List Bool -> Nat)
    (cq : CompF R (fun z => tr (qz z + 1))) (ce : CompF R (fun z => tr (ez z + 1)))
    (cB : CompF R (fun z => tr (Bz z))) (ct : CompF R (fun z => tr (tz z)))
    (hq : forall z, R z -> qz z + 1 <= z.length) (he : forall z, R z -> ez z + 1 <= z.length)
    (hB : forall z, R z -> Bz z <= z.length) (ht : forall z, R z -> tz z <= z.length) :
    CompF R (fun z => cV (envCode (envQ (qz z) (ez z) (Bz z) (tz z)))) := by
  have c1 := Found.Pnp3280.cf_rngC R _ (fun z => qz z + 1) cq (fun _ _ => rfl) hq
  have c2 := Found.Pnp3278.cf_vcN R _ (fun z => qz z + 1) cq (fun _ _ => rfl) hq
  have c3 := Found.Pnp3278.cf_vcN R _ (fun z => ez z + 1) ce (fun _ _ => rfl) he
  have c5 := Found.Pnp3278.cf_vcN R _ Bz cB (fun _ _ => rfl) hB
  have c6 := Found.Pnp3278.cf_vcN R _ tz ct (fun _ _ => rfl) ht
  have cA : CompF R (fun z => enc (cV (vcL vcN (LibSum.rng (qz z + 1)))) (enc (cV (vcN (qz z + 1)))
      (enc (cV (vcN (ez z + 1))) (enc (cV (vcN (ez z + 1))) (enc (cV (vcN (Bz z))) (enc (cV (vcN (tz z))) NIL)))))) :=
    cf_cons2 R _ _ c1 (cf_cons2 R _ _ c2 (cf_cons2 R _ _ c3 (cf_cons2 R _ _ c3 (cf_cons2 R _ _ c5
      (cf_cons2 R _ _ c6 (cf_const R NIL))))))
  exact cf_ext R _ _ cA (fun z _ => envQ_code (qz z) (ez z) (Bz z) (tz z))

/-- **the front input with a computed pad is one program.** -/
theorem cf_frontIn (R : List Bool -> Prop) (pz : List Bool -> List Bool) (cp : CompF R pz) (qz ez Bz tz : List Bool -> Nat)
    (cq : CompF R (fun z => tr (qz z + 1))) (ce : CompF R (fun z => tr (ez z + 1)))
    (cB : CompF R (fun z => tr (Bz z))) (ct : CompF R (fun z => tr (tz z)))
    (hq : forall z, R z -> qz z + 1 <= z.length) (he : forall z, R z -> ez z + 1 <= z.length)
    (hB : forall z, R z -> Bz z <= z.length) (ht : forall z, R z -> tz z <= z.length) :
    CompF R (fun z => enc (pz z) (cV (envCode (envQ (qz z) (ez z) (Bz z) (tz z))))) :=
  cf_cons2 R _ _ cp (cf_envQ R qz ez Bz tz cq ce cB ct hq he hB ht)

end Found.Pnp3282

#print axioms Found.Pnp3282.envQ_code
#print axioms Found.Pnp3282.cf_envQ
#print axioms Found.Pnp3282.cf_frontIn

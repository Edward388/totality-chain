/-
  T330 piece 3216. found/Pnp3216 -- chain 3, step C3-7 s4 (TLA9f-18o): the value of the seed-table program. On the code
  of a seed context r the program of cf_seedV (Pnp3215) outputs the code of seedN q (g0 :: g) E n els' t (den_seedT,
  Pnp3152; decE_ok, Pnp3214), the value list of window 4's seed list seedG (vl_seedG, Pnp3146) (seedV_val, seedV_out).
  So cf_seedV computes, on every input of RS, the code of window 4's seed list for the field and parameters that the
  input describes.
    * seedV_val, seedV_out.
  CIC dependence: none.
-/
import found.Pnp3215
namespace Found.Pnp3216
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3146 (seedN)
open Found.Pnp3212 (GS seedV)
open Found.Pnp3214 (decE decE_ok)

/-- **the seed-table program's value on a seed context.** -/
theorem seedV_val (q g0 : Nat) (g : List Nat) (r : Env GS) (hp : r.get (.s (.s .z)) = q + 1)
    (hng : r.get .z = mapMd (q + 1) (mulL q (g0 :: g))) (hd : r.get (.s (.s (.s .z))) = g.length + 1) :
    den seedV r = seedN q (g0 :: g) (r.get (.s (.s (.s (.s .z))))) (r.get (.s (.s (.s (.s (.s .z))))))
      (r.get (.s .z)) (r.get (.s (.s (.s (.s (.s (.s .z))))))) :=
  Found.Pnp3152.den_seedT q g0 g _ _ _ _ _ _ _ r hp hng hd

/-- **its output on the code of a seed context is the code of the seed list.** -/
theorem seedV_out (q g0 : Nat) (g : List Nat) (r : Env GS) (hp : r.get (.s (.s .z)) = q + 1)
    (hng : r.get .z = mapMd (q + 1) (mulL q (g0 :: g))) (hd : r.get (.s (.s (.s .z))) = g.length + 1) :
    cV (vc (.list (.list (.list .nat))) (den seedV (decE GS (cV (envCode r))))) =
      cV (vc (.list (.list (.list .nat))) (seedN q (g0 :: g) (r.get (.s (.s (.s (.s .z)))))
        (r.get (.s (.s (.s (.s (.s .z)))))) (r.get (.s .z)) (r.get (.s (.s (.s (.s (.s (.s .z))))))))) := by
  rw [decE_ok, seedV_val q g0 g r hp hng hd]

end Found.Pnp3216

#print axioms Found.Pnp3216.seedV_val
#print axioms Found.Pnp3216.seedV_out

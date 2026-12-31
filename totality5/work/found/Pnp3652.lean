/-
  T330 piece 3652. found/Pnp3652 -- chain 3, step c5d-15f: the value bound of the front term at computed arguments.
  frontAt k e B t (Pnp3347) binds the tuple tupT k e B t, reads its six fields by projections, and runs the closed
  front term frontT (Pnp3240) renamed into the extended context. A projection of a term with a value bound keeps the
  bound, since a field codes in at most as many bits as its pair (vb_fst, vb_snd with cl, cr of Pnp3404); the renamed
  front term has the value bound of frontT at envR k e B t r (vb_ren of Pnp3011 with agree_app). So frontAt has value
  bound V when the tuple does, the front term does at envR, and the result codes in at most V bits (vb_frontAt).
    * vb_fst, vb_snd, vb_frontAt.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3347
import found.Pnp3404
import found.Pnp3011

namespace Found.Pnp3652
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3240 (GI frontT)
open Found.Pnp3347 (tupT frontAt envR appR agree_app qTy)

theorem vb_fst {C : List Ty} {a b : Ty} (V : Nat) (p : Tm C (.prod a b)) (r : Env C) (h : VB V p r) :
    VB V (.fst p) r :=
  ⟨Nat.le_trans (Found.Pnp3404.cl (den p r)) (vb_res V p r h), h⟩

theorem vb_snd {C : List Ty} {a b : Ty} (V : Nat) (p : Tm C (.prod a b)) (r : Env C) (h : VB V p r) :
    VB V (.snd p) r :=
  ⟨Nat.le_trans (Found.Pnp3404.cr (den p r)) (vb_res V p r h), h⟩

/-- **the value bound of the front term at computed arguments.** -/
theorem vb_frontAt {C : List Ty} (k e B t : Tm C .nat) (r : Env C) (V : Nat)
    (htv : VB V (tupT k e B t) r) (hF : VB V frontT (envR k e B t r))
    (hres : (cV (vc (.list (.list (.list .nat))) (den (frontAt k e B t) r))).length <= V) :
    VB V (frontAt k e B t) r := by
  have hc : (cV (vc qTy (den (tupT k e B t) r))).length <= V := vb_res V _ r htv
  refine ⟨hres, htv, hres, ?_, hres, ?_, hres, ?_, hres, ?_, hres, ?_, hres, ?_, ?_⟩
  · exact vb_snd V _ _ (vb_snd V _ _ (vb_snd V _ _ (vb_snd V _ _ (vb_snd V _ _ hc))))
  · exact vb_fst V _ _ (vb_snd V _ _ (vb_snd V _ _ (vb_snd V _ _ (vb_snd V _ _ hc))))
  · exact vb_fst V _ _ (vb_snd V _ _ (vb_snd V _ _ (vb_snd V _ _ hc)))
  · exact vb_fst V _ _ (vb_snd V _ _ (vb_snd V _ _ hc))
  · exact vb_fst V _ _ (vb_snd V _ _ hc)
  · exact vb_fst V _ _ hc
  · exact Found.Pnp3011.vb_ren V frontT _ (envR k e B t r) _ (agree_app _ (envR k e B t r)) hF

end Found.Pnp3652

#print axioms Found.Pnp3652.vb_fst
#print axioms Found.Pnp3652.vb_snd
#print axioms Found.Pnp3652.vb_frontAt

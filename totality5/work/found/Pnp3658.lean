/-
  T330 piece 3658. found/Pnp3658 -- chain 3, step c5d-15l: the front term at computed arguments equals the prime
  environment.
  envR k e B t r (Pnp3347) is the environment rngT (k + 1), k + 1, e + 1, e + 1, B, t; since rngT denotes rng
  (den_rngT) it is envQ (den k r) (den e r) (den B r) (den t r) (Pnp3276) (envR_eq). So the per-layer hypothesis hF of
  vb_frontAt (Pnp3652) is vb_frontQ (Pnp3657) at the denotations, and frontAt has value bound WF (Mz Z) when the tuple
  does and the result codes in at most that many bits (vb_frontAtQ).
    * envR_eq, vb_frontAtQ.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3657
import found.Pnp3652

namespace Found.Pnp3658
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3215 (Mz)
open Found.Pnp3240 (GI frontT)
open Found.Pnp3251 (WF)
open Found.Pnp3259 (EW envB)
open Found.Pnp3276 (envQ)
open Found.Pnp3347 (tupT frontAt envR)

theorem envR_eq {C : List Ty} (k e B t : Tm C .nat) (r : Env C) :
    envR k e B t r = envQ (den k r) (den e r) (den B r) (den t r) :=
  congrArg (fun l : List Nat => (Env.cons (t := .list .nat) l
    (.cons (Nat.succ (den k r)) (.cons (Nat.succ (den e r)) (.cons (Nat.succ (den e r)) (.cons (den B r)
      (.cons (den t r) .nil))))) : Env GI)) (Found.Pnp3347.den_rngT (.succ k) r)

/-- **frontAt at a prime has value bound WF (Mz Z) under one size bound Z.** -/
theorem vb_frontAtQ {C : List Ty} (k e B t : Tm C .nat) (r : Env C) (q e0 B0 t0 X N Z : Nat)
    (hk : den k r = q) (he : den e r = e0) (hB : den B r = B0) (ht : den t r = t0)
    (hq : 1 <= q /\ LibZp.Prime1 q)
    (hX : Nat.le (q + 1) X) (h2 : Nat.le (e0 + 1) X) (h4 : Nat.le B0 X) (h5 : Nat.le t0 X)
    (hN1 : Nat.le (q + 1) N) (hN2 : Nat.le (e0 + 1) N)
    (hZ : (cV (envCode (envQ q e0 B0 t0))).length <= Z)
    (h14 : envB (EW X N) 14 <= Z) (h8 : envB (EW X N) 8 <= Z)
    (hEK : Nat.le (Nat.pow (q + 1) (e0 + 1)) Z)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (q + 1) (e0 + 1)) (Nat.pow (q + 1) (e0 + 1))) t0) Z)
    (htv : VB (WF (Mz Z)) (tupT k e B t) r)
    (hres : (cV (vc (.list (.list (.list .nat))) (den (frontAt k e B t) r))).length <= WF (Mz Z)) :
    VB (WF (Mz Z)) (frontAt k e B t) r := by
  have hF := Found.Pnp3657.vb_frontQ q e0 B0 t0 X N Z hq hX h2 h4 h5 hN1 hN2 hZ h14 h8 hEK hK
  have hQ : envQ (den k r) (den e r) (den B r) (den t r) = envQ q e0 B0 t0 := by
    rw [hk, he, hB, ht]
  rw [<- hQ, <- envR_eq k e B t r] at hF
  exact Found.Pnp3652.vb_frontAt k e B t r _ htv hF hres

end Found.Pnp3658

#print axioms Found.Pnp3658.envR_eq
#print axioms Found.Pnp3658.vb_frontAtQ

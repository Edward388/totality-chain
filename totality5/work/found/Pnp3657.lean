/-
  T330 piece 3657. found/Pnp3657 -- chain 3, step c5d-15k: the front term's value bound at the prime environment envQ.
  For a prime q + 1 (q >= 1) the front environment envQ q e B t (Pnp3276) has E' = rng (q + 1). By prime_cases
  (Pnp3274) q is 1 or k m; in both cases the seed search finds a seed value list g0 :: g of length e with entries at
  most q (seed_shape2 of Pnp3272, seed_shape of Pnp3257 with vlE2, vlE of Pnp3276), so seed_shapeQ. With the code
  bounds env8_le, envF_le (Pnp3259) at X >= q + 1, e + 1, B, t and N >= q + 1, e + 1, the hypotheses of vb_frontZ
  (Pnp3656) reduce to Z bounding the environment code, envB (EW X N) 14, the table size (q + 1)^(e + 1) and its square
  power to the t (vb_frontQ).
    * seed_shapeQ, vb_frontQ.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3656
import found.Pnp3276
import found.Pnp3272
import found.Pnp3257

namespace Found.Pnp3657
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB allB_mono)
open Found.Pnp3215 (Mz)
open Found.Pnp3240 (GI hvF env8 envF frontT)
open Found.Pnp3251 (WF)
open Found.Pnp3259 (EW envB env8_le envF_le)
open Found.Pnp3276 (envQ)

/-- **the seed search at a prime environment finds a seed list of length e with entries at most q.** -/
theorem seed_shapeQ (q e B t : Nat) (hq : 1 <= q /\ LibZp.Prime1 q) :
    Exists fun g0 : Nat => Exists fun g : List Nat => (hvF (envQ q e B t)).2 = g0 :: g /\
      e + 1 = g.length + 1 /\ allB q (g0 :: g) :=
  match Found.Pnp3274.prime_cases q hq.1 hq.2 with
  | Or.inl e1 => by
    subst e1
    exact Found.Pnp3272.seed_shape2 (envQ 1 e B t) Found.Pnp3276.vlE2.symm rfl (Nat.succ_le_succ (Nat.zero_le e))
  | Or.inr ⟨m, em⟩ => by
    subst em
    exact Found.Pnp3257.seed_shape m hq.2 (envQ (LibEulerCrit.k m) e B t) (Found.Pnp3276.vlE m).symm rfl
      (Nat.succ_le_succ (Nat.zero_le e))

theorem allB_rng (q : Nat) : allB q (LibSum.rng (q + 1)) :=
  Found.Pnp3257.allB_of_lt q _ (Found.Pnp3276.rng_lt (q + 1))

/-- **the front term's value bound at the prime environment, under one size bound Z.** -/
theorem vb_frontQ (q e B t X N Z : Nat) (hq : 1 <= q /\ LibZp.Prime1 q)
    (hX : Nat.le (q + 1) X) (h2 : Nat.le (e + 1) X) (h4 : Nat.le B X) (h5 : Nat.le t X)
    (hN1 : Nat.le (q + 1) N) (hN2 : Nat.le (e + 1) N)
    (hZ : (cV (envCode (envQ q e B t))).length <= Z) (h14 : envB (EW X N) 14 <= Z) (h8 : envB (EW X N) 8 <= Z)
    (hEK : Nat.le (Nat.pow (q + 1) (e + 1)) Z)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (q + 1) (e + 1)) (Nat.pow (q + 1) (e + 1))) t) Z) :
    VB (WF (Mz Z)) frontT (envQ q e B t) := by
  have ⟨g0, g, hg, hn', hgB⟩ := seed_shapeQ q e B t hq
  have hlen : (LibSum.rng (q + 1)).length = q + 1 := Found.Pnp3257.len_rngA (q + 1)
  have hq' : q <= X := Nat.le_trans (Nat.le_succ q) hX
  have hEB : allB X (LibSum.rng (q + 1)) := allB_mono q X hq' _ (allB_rng q)
  have hEl : (LibSum.rng (q + 1)).length <= N := Nat.le_trans (Nat.le_of_eq hlen) hN1
  have hgl : (hvF (envQ q e B t)).2.length <= N := by
    rw [hg]
    exact Nat.le_trans (Nat.le_of_eq hn'.symm) hN2
  have hgX : allB X (hvF (envQ q e B t)).2 := by
    rw [hg]
    exact allB_mono q X hq' _ hgB
  have hE1 : 1 <= (LibSum.rng (q + 1)).length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le q)) (Nat.le_of_eq hlen.symm)
  have hpow : Nat.pow (LibSum.rng (q + 1)).length (e + 1) = Nat.pow (q + 1) (e + 1) :=
    congrArg (fun a => Nat.pow a (e + 1)) hlen
  exact Found.Pnp3656.vb_frontZ Z q g0 g (envQ q e B t) hZ hg rfl hn' hgB (allB_rng q) hE1
    (Nat.le_trans (Nat.le_of_eq hpow) hEK)
    (Found.Pnp3257.pow_pos1 _ hE1 _)
    (Nat.le_trans (Nat.le_of_eq (congrArg (fun a => Nat.pow (Nat.mul a a) t) hpow)) hK)
    (Nat.le_trans (env8_le X N (envQ q e B t) hEB hEl hX h2 h2 h4 h5 hgX hgl) h14)
    (Nat.le_trans (envF_le X N q (envQ q e B t) hq' hEB hEl hX h2 h2 h4 h5 hgl) h8)

end Found.Pnp3657

#print axioms Found.Pnp3657.seed_shapeQ
#print axioms Found.Pnp3657.allB_rng
#print axioms Found.Pnp3657.vb_frontQ

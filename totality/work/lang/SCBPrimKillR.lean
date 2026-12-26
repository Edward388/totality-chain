/-
  lang/SCBPrimKillR — SC_MAP step S11-B5q: Λ kills the primitive vectors of the Lefschetz decomposition over any
  commutative ring R (the R-model versions of lang/SCBPrimKill and lang/SCBGoodKill, for the decomposition of
  lang/SCBLefDecR). With [L, Λ] = e − N on weight e (as in lang/SCBStringR), iterating the commutator gives
      L^(j+1) Λ v − Λ L^(j+1) v = d_j L^j v,   d_0 = e − N,   d_(j+1) = d_j + (e + 2(j+1) − N)        (dR, comm_itR)
  so for p of weight m + 2 with m + k + 2 = N and L^(k+1) p = 0 the vector Λ p has L^(k+2) Λ p = 0, and hard
  Lefschetz injectivity on weight m (hypothesis inj, no sorry) gives Λ p = 0 (prim_killR). With Λ = 0 on weights 0
  and 1 (H^(−1) = H^(−2) = 0), every p_t of a decomposition GoodR is killed by Λ (KGoodR, good_killR).
    dR, comm_itR, prim_killR, KGoodR, good_killR
  Lean 4 core plus lang/SCBLefDecR; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBLefDecR

namespace SCBPrimKillR

open DetChain LibRing SCBLag SCBStringR SCBLefDecR
open SCBEig (ofN)

section
variable {R : Type} (K : CRing R)

/-- d_j for weight e. -/
def dR (e N : Nat) : Nat → R
  | 0 => K.add (ofN K e) (K.neg (ofN K N))
  | j + 1 => K.add (dR e N j) (K.add (ofN K (e + (j + 1) + (j + 1))) (K.neg (ofN K N)))

/-- **L^(j+1) Λ v − Λ L^(j+1) v = d_j L^j v.** -/
theorem comm_itR (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (e : Nat) (v : Nat → R) (hv : HomR K wt e v) :
    ∀ j i, K.add (itR L (j + 1) (Λ v) i) (K.neg (Λ (itR L (j + 1) v) i)) = K.mul (dR K e N j) (itR L j v i)
  | 0, i => hc e v hv i
  | j + 1, i => by
    have ih := comm_itR wt N L Λ hL hLw hc e v hv j
    have a1 : L (itR L (j + 1) (Λ v)) i
        = L (fun t => K.add (Λ (itR L (j + 1) v) t) (K.mul (dR K e N j) (itR L j v t))) i :=
      hL.2.2 _ _ (fun t => by
        rw [← ih t]
        lib_ring) i
    have a2 : L (fun t => K.add (Λ (itR L (j + 1) v) t) (K.mul (dR K e N j) (itR L j v t))) i
        = K.add (L (Λ (itR L (j + 1) v)) i) (K.mul (dR K e N j) (L (itR L j v) i)) := by
      rw [hL.1 (Λ (itR L (j + 1) v)) (fun t => K.mul (dR K e N j) (itR L j v t)) i, hL.2.1 (dR K e N j) (itR L j v) i]
    have c : K.add (L (Λ (itR L (j + 1) v)) i) (K.neg (Λ (L (itR L (j + 1) v)) i))
        = K.mul (K.add (ofN K (e + (j + 1) + (j + 1))) (K.neg (ofN K N))) (L (itR L j v) i) :=
      hc _ (itR L (j + 1) v) (itR_homK K wt L hLw (j + 1) e v hv) i
    show K.add (L (itR L (j + 1) (Λ v)) i) (K.neg (Λ (L (itR L (j + 1) v)) i))
      = K.mul (K.add (dR K e N j) (K.add (ofN K (e + (j + 1) + (j + 1))) (K.neg (ofN K N)))) (L (itR L j v) i)
    rw [a1, a2]
    have hx : L (Λ (itR L (j + 1) v)) i
        = K.add (K.add (L (Λ (itR L (j + 1) v)) i) (K.neg (Λ (L (itR L (j + 1) v)) i))) (Λ (L (itR L (j + 1) v)) i) := by
      lib_ring
    rw [hx, c]
    lib_ring

/-- **Λ kills a primitive vector over R (hard Lefschetz injectivity as a hypothesis).** -/
theorem prim_killR (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (inj : ∀ m k, m + k = N → ∀ v : Nat → R, HomR K wt m v → (∀ i, itR L k v i = K.zero) → ∀ i, v i = K.zero)
    (m k : Nat) (hN : m + (k + 1 + 1) = N) (p : Nat → R) (hp : HomR K wt (m + 2) p)
    (hprim : ∀ i, itR L (k + 1) p i = K.zero) : ∀ i, Λ p i = K.zero := by
  apply inj m (k + 1 + 1) hN (Λ p) (hΛw m p hp)
  intro i
  have c := comm_itR K wt N L Λ hL hLw hc (m + 2) p hp (k + 1) i
  have z1 : ∀ j, L (itR L (k + 1) p) j = K.zero := fun j => zero_map K L hL _ hprim j
  have z2 : Λ (itR L (k + 1 + 1) p) i = K.zero := zero_map K Λ hΛ (L (itR L (k + 1) p)) z1 i
  have hx : itR L (k + 1 + 1) (Λ p) i
      = K.add (K.add (itR L (k + 1 + 1) (Λ p) i) (K.neg (Λ (itR L (k + 1 + 1) p) i))) (Λ (itR L (k + 1 + 1) p) i) := by
    lib_ring
  rw [hx, c, z2, hprim i]
  lib_ring

/-- every p_t of the list is killed by Λ (along the weights m, m − 2, …). -/
def KGoodR (Λ : (Nat → R) → Nat → R) : Nat → Nat → List (Nat → R) → Prop
  | _, _, [] => True
  | m, k, p :: ps => (∀ i, Λ p i = K.zero) ∧ ∀ m', m' + 2 = m → KGoodR Λ m' (k + 2) ps

/-- **Λ kills every primitive vector of a Lefschetz decomposition over R.** -/
theorem good_killR (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (inj : ∀ m k, m + k = N → ∀ v : Nat → R, HomR K wt m v → (∀ i, itR L k v i = K.zero) → ∀ i, v i = K.zero)
    (hΛ0 : ∀ v : Nat → R, HomR K wt 0 v → ∀ i, Λ v i = K.zero)
    (hΛ1 : ∀ v : Nat → R, HomR K wt 1 v → ∀ i, Λ v i = K.zero) :
    ∀ (ps : List (Nat → R)) m k, m + k = N → GoodR K wt L m k ps → KGoodR K Λ m k ps
  | [], _, _, _, _ => trivial
  | p :: ps, m, k, hN, ⟨hp, hpr, hrest⟩ => by
    refine ⟨?_, fun m' e => good_killR wt N L Λ hL hΛ hLw hΛw hc inj hΛ0 hΛ1 ps m' (k + 2) ?_ (hrest m' e)⟩
    · cases m with
      | zero => exact hΛ0 p hp
      | succ m1 =>
        cases m1 with
        | zero => exact hΛ1 p hp
        | succ m2 =>
          exact prim_killR K wt N L Λ hL hΛ hLw hΛw hc inj m2 k (by rw [← hN]; lib_nat) p hp hpr
    · rw [← hN, ← e]
      lib_nat

end

end SCBPrimKillR

#print axioms SCBPrimKillR.dR
#print axioms SCBPrimKillR.comm_itR
#print axioms SCBPrimKillR.prim_killR
#print axioms SCBPrimKillR.KGoodR
#print axioms SCBPrimKillR.good_killR

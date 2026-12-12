/-
  lang/SatIC — iterated saturation (LGL P2d-0, T4, Tr23f-3g, K7c, MG9a): a ring integrally closed at ℓ is closed
  at every ℓ^k. In a commutative ring R, assume (as lang/IntClosedA, lang/LayerIC give for ℤ[y]/(G))
      IC:  z^n + c_0 ℓ z^(n−1) + … + c_(n−1) ℓ^n = ℓ^n c   ⇒   z ∈ ℓ R          (homogenised form HomVal.hq)
      ℓ is not a zero divisor.
  Then for every k (sat_ic):
      z^n + c_0 ℓ^k z^(n−1) + … + c_(n−1) ℓ^(kn) = ℓ^(kn) c   ⇒   z ∈ ℓ^k R,
  i.e. z/ℓ^k integral ⇒ z/ℓ^k ∈ R. Step: Q(z) with L = ℓ ℓ^k is a relation for z/ℓ with coefficients c_i ℓ^(k(i+1))
  (hq_absorb), so z = ℓ z₁; then Q(ℓ z₁) = ℓ^n Q₁(z₁) (hq_scale) and cancelling ℓ^n gives the relation for z₁/ℓ^k.
    sc, len_sc, hq_scale, hq_absorb, cancel_eq, sat_ic
  Lean 4 core plus lang/IntClosedA; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.IntClosedA

namespace SatIC

open DetChain LibRing UnitNil HomVal

section
variable {R : Type} (K : CRing R)

/-- the coefficients c_i a^(k+i+1). -/
def sc (a : R) : Nat → List R → List R
  | _, [] => []
  | k, c :: cs => K.mul c (pw K a (k + 1)) :: sc a (k + 1) cs

theorem len_sc (a : R) : ∀ (k : Nat) (cs : List R), (sc K a k cs).length = cs.length
  | _, [] => rfl
  | k, _ :: cs => congrArg Nat.succ (len_sc a (k + 1) cs)

/-- **homogeneity**: Q(u z; u l) = u^n Q(z; l). -/
theorem hq_scale (u z l : R) : ∀ (cs : List R) (k : Nat) (acc : R),
    hq K (K.mul u z) (K.mul u l) k cs (K.mul (pw K u k) acc) = K.mul (pw K u (k + cs.length)) (hq K z l k cs acc)
  | [], _, _ => rfl
  | c :: cs, k, acc => by
    show hq K (K.mul u z) (K.mul u l) (k + 1) cs
        (K.add (K.mul (K.mul (pw K u k) acc) (K.mul u z)) (K.mul c (pw K (K.mul u l) (k + 1))))
      = K.mul (pw K u (k + (cs.length + 1)))
        (hq K z l (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K l (k + 1)))))
    have e : K.add (K.mul (K.mul (pw K u k) acc) (K.mul u z)) (K.mul c (pw K (K.mul u l) (k + 1)))
        = K.mul (pw K u (k + 1)) (K.add (K.mul acc z) (K.mul c (pw K l (k + 1)))) := by
      rw [pw_mul']
      show K.add (K.mul (K.mul (pw K u k) acc) (K.mul u z)) (K.mul c (K.mul (K.mul (pw K u k) u) (pw K l (k + 1))))
        = K.mul (K.mul (pw K u k) u) (K.add (K.mul acc z) (K.mul c (pw K l (k + 1))))
      lib_ring
    rw [e, hq_scale u z l cs (k + 1), show k + 1 + cs.length = k + (cs.length + 1) by lib_nat]

/-- **absorbing a factor of l into the coefficients.** -/
theorem hq_absorb (a z l : R) : ∀ (cs : List R) (k : Nat) (acc : R),
    hq K z (K.mul a l) k cs acc = hq K z l k (sc K a k cs) acc
  | [], _, _ => rfl
  | c :: cs, k, acc => by
    show hq K z (K.mul a l) (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K (K.mul a l) (k + 1))))
      = hq K z l (k + 1) (sc K a (k + 1) cs) (K.add (K.mul acc z) (K.mul (K.mul c (pw K a (k + 1))) (pw K l (k + 1))))
    rw [hq_absorb a z l cs (k + 1), pw_mul']
    have e : K.mul c (K.mul (pw K a (k + 1)) (pw K l (k + 1))) = K.mul (K.mul c (pw K a (k + 1))) (pw K l (k + 1)) := by
      lib_ring
    rw [e]

/-- cancelling a power of a non-zero-divisor. -/
theorem cancel_eq (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero) (n : Nat) (x y : R)
    (h : K.mul (pw K l n) x = K.mul (pw K l n) y) : x = y := by
  have h0 : K.mul (pw K l n) (K.add x (K.neg y)) = K.zero := by
    have e : K.mul (pw K l n) (K.add x (K.neg y)) = K.add (K.mul (pw K l n) x) (K.neg (K.mul (pw K l n) y)) := by
      lib_ring
    rw [e, h]
    lib_ring
  have h1 := IntClosedA.cancel_pow K l hnzd n _ h0
  calc x = K.add (K.add x (K.neg y)) y := by lib_ring
    _ = K.add K.zero y := by rw [h1]
    _ = y := by lib_ring

/-- **a ring integrally closed at ℓ is integrally closed at every ℓ^k.** -/
theorem sat_ic (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero)
    (IC : ∀ (z c c0 : R) (cs : List R), hq K z l 0 (c0 :: cs) K.one = K.mul (pw K l (cs.length + 1)) c →
      Exists fun a : R => z = K.mul l a) :
    ∀ (k : Nat) (z c c0 : R) (cs : List R),
      hq K z (pw K l k) 0 (c0 :: cs) K.one = K.mul (pw K (pw K l k) (cs.length + 1)) c →
      Exists fun a : R => z = K.mul (pw K l k) a
  | 0, z, _, _, _, _ => ⟨z, by show z = K.mul K.one z; lib_ring⟩
  | k + 1, z, c, c0, cs, h => by
    -- z/ℓ is integral: absorb ℓ^k into the coefficients
    have hL : pw K l (k + 1) = K.mul (pw K l k) l := rfl
    rw [hL, hq_absorb] at h
    have h1 : hq K z l 0 (K.mul c0 (pw K (pw K l k) (0 + 1)) :: sc K (pw K l k) (0 + 1) cs) K.one
        = K.mul (pw K l ((sc K (pw K l k) (0 + 1) cs).length + 1))
          (K.mul (pw K (pw K l k) (cs.length + 1)) c) := by
      rw [len_sc]
      refine h.trans ?_
      rw [pw_mul']
      lib_ring
    obtain ⟨z1, hz1⟩ := IC z _ _ _ h1
    -- the relation for z₁/ℓ^k
    have hn : 0 + (c0 :: cs).length = cs.length + 1 := show 0 + (cs.length + 1) = cs.length + 1 by lib_nat
    have hs := hq_scale K l z1 (pw K l k) (c0 :: cs) 0 K.one
    rw [hn] at hs
    have h2 : K.mul (pw K l (cs.length + 1)) (hq K z1 (pw K l k) 0 (c0 :: cs) K.one)
        = K.mul (pw K l (cs.length + 1)) (K.mul (pw K (pw K l k) (cs.length + 1)) c) := by
      rw [← hs]
      have e1 : K.mul l z1 = z := hz1.symm
      have e2 : K.mul (pw K l 0) K.one = K.one := by
        show K.mul K.one K.one = K.one
        lib_ring
      rw [e1, e2]
      have e3 : K.mul l (pw K l k) = K.mul (pw K l k) l := K.mul_comm _ _
      rw [e3, hq_absorb, h, pw_mul']
      lib_ring
    obtain ⟨a, ha⟩ := sat_ic l hnzd IC k z1 c c0 cs (cancel_eq K l hnzd _ _ _ h2)
    refine ⟨a, ?_⟩
    rw [hz1, ha]
    show K.mul l (K.mul (pw K l k) a) = K.mul (K.mul (pw K l k) l) a
    lib_ring

end

end SatIC

#print axioms SatIC.sc
#print axioms SatIC.len_sc
#print axioms SatIC.hq_scale
#print axioms SatIC.hq_absorb
#print axioms SatIC.cancel_eq
#print axioms SatIC.sat_ic

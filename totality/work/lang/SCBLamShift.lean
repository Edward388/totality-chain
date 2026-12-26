/-
  lang/SCBLamShift — SC_MAP step S11-B5w: Λ^s on a string from level t (the inverse clause of hstr on w_t = L^t p_t).
  For p of weight m, Λ p = 0 and string parameter k (lang/SCBStringR hypotheses), Λ L^(r+1) p = c_r L^r p with
  c_r = (r + 1)(k − r) (cS), so
      Λ^s L^(t+s) p = (c_(t+s−1) ⋯ c_t) L^t p                          (lam_shift; prodSh)
  and if every positive integer is invertible and t + s ≤ k the scalar is invertible (prodSh_inv): each
  c_(t+r), r < s, is (t + r + 1)(k − t − r) with k − t − r ≥ 1. With s = d − i this inverts L^(d−i) on the string
  vectors L^t p_t of H^i (lang/SCBSepGen.lefB_of_eig, clause lamPow G (d − i) (L^(d−i) w_t) = c_t w_t).
    cS, prodSh, lam_shift, prodSh_inv
  Lean 4 core plus lang/SCBMuInv; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBMuInv

namespace SCBLamShift

open DetChain LibRing SCBLag SCBStringR SCBMuInv
open SCBEig (ofN ofN_add Inv1 InvNat inv_one inv_mul)
open SCBInv (lamPow)

section
variable {R : Type} (K : CRing R)

/-- c_r = (r + 1)(k − r). -/
def cS (k r : Nat) : R := K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))

/-- c_(t+s−1) ⋯ c_t. -/
def prodSh (k t : Nat) : Nat → R
  | 0 => K.one
  | s + 1 => K.mul (cS K k (t + s)) (prodSh k t s)

/-- **Λ^s L^(t+s) p = (c_(t+s−1) ⋯ c_t) L^t p.** -/
theorem lam_shift (wt : Nat → Nat) (m k : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m + k)))) (v i))
    (p : Nat → R) (hp : HomR K wt m p) (hΛp : ∀ j, Λ p j = K.zero) (t : Nat) :
    ∀ s i, lamPow Λ s (itR L (t + s) p) i = K.mul (prodSh K k t s) (itR L t p i)
  | 0, i => by
    show itR L t p i = K.mul K.one (itR L t p i)
    lib_ring
  | s + 1, i => by
    rw [← pow_swap K Λ hΛ s (itR L (t + (s + 1)) p) i,
      pow_ext K Λ hΛ s (Λ (itR L (t + (s + 1)) p)) (fun j => K.mul (cS K k (t + s)) (itR L (t + s) p j))
        (lam_stringR K wt m k L Λ hL hLw hc p hp hΛp (t + s)) i,
      pow_scal K Λ hΛ s _ (itR L (t + s) p) i, lam_shift wt m k L Λ hL hΛ hLw hc p hp hΛp t s i]
    show K.mul (cS K k (t + s)) (K.mul (prodSh K k t s) (itR L t p i))
      = K.mul (K.mul (cS K k (t + s)) (prodSh K k t s)) (itR L t p i)
    lib_ring

/-- **the scalar is invertible when t + s ≤ k.** -/
theorem prodSh_inv (hI : InvNat K) (k t : Nat) : ∀ s, t + s ≤ k → Inv1 K (prodSh K k t s)
  | 0, _ => inv_one K
  | s + 1, h => by
    obtain ⟨j, hj⟩ := le_split h
    have hd : Inv1 K (K.add (ofN K k) (K.neg (ofN K (t + s)))) := by
      rw [hj]
      show Inv1 K (K.add (ofN K ((t + s) + 1 + j)) (K.neg (ofN K (t + s))))
      rw [diff_ofN K (t + s) j]
      exact hI j
    exact inv_mul K _ _ (inv_mul K _ _ (hI (t + s)) hd) (prodSh_inv hI k t s (Nat.le_of_succ_le h))

end

end SCBLamShift

#print axioms SCBLamShift.cS
#print axioms SCBLamShift.prodSh
#print axioms SCBLamShift.lam_shift
#print axioms SCBLamShift.prodSh_inv

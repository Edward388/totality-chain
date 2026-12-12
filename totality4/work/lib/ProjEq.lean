/-
  lib/ProjEq.lean — T46 shared library: projective equality of coordinate vectors (agent2 BSD T39F-E1c-4: two
  nonzero values of the addition laws are proportional; the 2 × 2 minors lie in the curve ideal).
  u, v : Nat → R, coordinates i < n, any commutative ring:
    PEq n u v         u_i v_j = u_j v_i for all i, j < n   (all 2 × 2 minors vanish)
    peq_refl, peq_symm
    peq_trans         no zero divisors, v_k ≠ 0 (k < n): u ~ v, v ~ w ⇒ u ~ w
    peq_scale         u ~ c u
    scale_of_peq      u ~ v ⇒ u_k v = v_k u   (the scale witness from one coordinate)
    peq_of_cert       each minor equals Σ_t c_t E_t and every E_t vanishes ⇒ u ~ v
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sum
import lib.RingTac

namespace LibProjEq
open DetChain LibRing LibSum LibSemi

variable {R : Type} (K : CRing R) (n : Nat)

def PEq (u v : Nat → R) : Prop := ∀ i j, i < n → j < n → K.mul (u i) (v j) = K.mul (u j) (v i)

theorem peq_refl (u : Nat → R) : PEq K n u u := fun _ _ _ _ => K.mul_comm _ _

theorem peq_symm (u v : Nat → R) (h : PEq K n u v) : PEq K n v u := fun i j hi hj => by
  have e := h j i hj hi
  calc K.mul (v i) (u j) = K.mul (u j) (v i) := K.mul_comm _ _
    _ = K.mul (u i) (v j) := e
    _ = K.mul (v j) (u i) := K.mul_comm _ _

/-- **Transitivity through a vector with a nonzero coordinate.** -/
theorem peq_trans (hK : NoZD K) (u v w : Nat → R) (k : Nat) (hk : k < n) (hv : ¬ v k = K.zero)
    (h1 : PEq K n u v) (h2 : PEq K n v w) : PEq K n u w := fun i j hi hj => by
  have a1 := h1 i k hi hk
  have a2 := h1 j k hj hk
  have b1 := h2 k j hk hj
  have b2 := h2 k i hk hi
  have e : K.mul (K.mul (v k) (v k)) (K.add (K.mul (u i) (w j)) (K.neg (K.mul (u j) (w i)))) = K.zero := by
    have s1 : K.mul (K.mul (v k) (v k)) (K.mul (u i) (w j)) = K.mul (K.mul (u i) (v k)) (K.mul (v k) (w j)) := by lib_ring
    have s2 : K.mul (K.mul (v k) (v k)) (K.mul (u j) (w i)) = K.mul (K.mul (u j) (v k)) (K.mul (v k) (w i)) := by lib_ring
    have s3 : K.mul (K.mul (u k) (v i)) (K.mul (v j) (w k)) = K.mul (K.mul (u k) (v j)) (K.mul (v i) (w k)) := by lib_ring
    have e0 : K.mul (K.mul (v k) (v k)) (K.add (K.mul (u i) (w j)) (K.neg (K.mul (u j) (w i))))
        = K.add (K.mul (K.mul (v k) (v k)) (K.mul (u i) (w j))) (K.neg (K.mul (K.mul (v k) (v k)) (K.mul (u j) (w i)))) := by
      lib_ring
    rw [e0, s1, s2, a1, a2, b1, b2, s3]; lib_ring
  have hvv : ¬ K.mul (v k) (v k) = K.zero := fun h0 => match hK _ _ h0 with
    | Or.inl h => hv h
    | Or.inr h => hv h
  match hK _ _ e with
  | Or.inl h => exact absurd h hvv
  | Or.inr h =>
    have : K.mul (u i) (w j) = K.add (K.add (K.mul (u i) (w j)) (K.neg (K.mul (u j) (w i)))) (K.mul (u j) (w i)) := by
      lib_ring
    rw [this, h]; lib_ring

theorem peq_scale (u : Nat → R) (c : R) : PEq K n u (fun i => K.mul c (u i)) := fun i j _ _ => by
  show K.mul (u i) (K.mul c (u j)) = K.mul (u j) (K.mul c (u i)); lib_ring

/-- **The scale witness**: u ~ v ⇒ u_k v_i = v_k u_i. -/
theorem scale_of_peq (u v : Nat → R) (h : PEq K n u v) (k : Nat) (hk : k < n) (i : Nat) (hi : i < n) :
    K.mul (u k) (v i) = K.mul (v k) (u i) :=
  (h k i hk hi).trans (K.mul_comm _ _)

/-- **Minor certificate**: if every minor is Σ_t c_t E_t with all E_t = 0, then u ~ v. -/
theorem peq_of_cert {T : Type} (u v : Nat → R) (E : T → R) (ts : List T) (c : Nat → Nat → T → R)
    (hcert : ∀ i j, i < n → j < n → K.add (K.mul (u i) (v j)) (K.neg (K.mul (u j) (v i)))
      = sum (toSemi K) (fun t => K.mul (c i j t) (E t)) ts)
    (hE : ∀ t, t ∈ ts → E t = K.zero) : PEq K n u v := fun i j hi hj => by
  have z : sum (toSemi K) (fun t => K.mul (c i j t) (E t)) ts = K.zero :=
    (sum_ext_mem (toSemi K) _ (fun _ => K.zero) ts (fun t ht => by
      show K.mul (c i j t) (E t) = K.zero; rw [hE t ht]; lib_ring)).trans (sum_zero (toSemi K) ts)
  have e := (hcert i j hi hj).trans z
  have : K.mul (u i) (v j) = K.add (K.add (K.mul (u i) (v j)) (K.neg (K.mul (u j) (v i)))) (K.mul (u j) (v i)) := by
    lib_ring
  rw [this, e]; lib_ring

end LibProjEq

#print axioms LibProjEq.peq_refl
#print axioms LibProjEq.peq_symm
#print axioms LibProjEq.peq_trans
#print axioms LibProjEq.peq_scale
#print axioms LibProjEq.scale_of_peq
#print axioms LibProjEq.peq_of_cert

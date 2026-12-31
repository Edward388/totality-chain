/-
  lib/LucasFrob.lean — T46 shared library, cycle 664 (G475): Frobenius for Lucas sequences in characteristic p.

    castN_emb   castN n = (castN n, 0) in the extension ring gR K P (−Q)
    V_frob      p = k + 1 prime, p·1 = 0 ⇒ V_{np} = V_nᵖ
    V_p         V_p = Pᵖ
  Lean 4 core only, no axioms.
-/
import lib.LucasDiv
import lib.Frob

namespace LibLucasFrob
open DetChain LibRing LibLucasSeq LibLucasDbl LibQuad LibQuadGen

variable {R : Type} (K : CRing R) (P Q : R)

theorem castN_emb : ∀ n, castN (G K P Q) n = (castN K n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (G K P Q).add (G K P Q).one (castN (G K P Q) n) = _
    rw [castN_emb n]
    exact pext (rfl) (by show K.add K.zero K.zero = K.zero; lib_ring)

theorem pw_mul' {S : Type} (L : CRing S) (a : S) (m : Nat) : ∀ n, pw L a (m * n) = pw L (pw L a m) n
  | 0 => rfl
  | n + 1 => by
    show pw L a (m * n + m) = L.mul (pw L (pw L a m) n) (pw L a m)
    rw [pw_add', pw_mul' L a m n]

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **V_{np} = V_nᵖ** (characteristic p). -/
theorem V_frob (n : Nat) : V K P Q (n * (k + 1)) = pw K (V K P Q n) (k + 1) := by
  let z : R × R := (K.zero, K.one)
  let w : R × R := (P, K.neg K.one)
  have hP : (G K P Q).add z w = (P, K.zero) := pext (by show K.add K.zero P = P; lib_ring) (by show K.add K.one (K.neg K.one) = K.zero; lib_ring)
  have hQ : (G K P Q).mul z w = (Q, K.zero) := pext
    (by show K.add (K.mul K.zero P) (K.mul (K.neg Q) (K.mul K.one (K.neg K.one))) = Q; lib_ring)
    (by show K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.one P)) (K.mul P (K.mul K.one (K.neg K.one))) = K.zero; lib_ring)
  have hcG : castN (G K P Q) (k + 1) = (G K P Q).zero := by rw [castN_emb, hc]; rfl
  have e : V (G K P Q) (P, K.zero) (Q, K.zero) (n * (k + 1)) = pw (G K P Q) (V (G K P Q) (P, K.zero) (Q, K.zero) n) (k + 1) := by
    rw [← binetV (G K P Q) (P, K.zero) (Q, K.zero) z w hP hQ, ← binetV (G K P Q) (P, K.zero) (Q, K.zero) z w hP hQ,
      LibFrob.frob_add (G K P Q) k hp hcG, pw_mul', pw_mul']
  rw [V_emb, V_emb, pw_emb] at e
  exact congrArg Prod.fst e

include hp hc in
theorem V_p : V K P Q (k + 1) = pw K P (k + 1) := by
  have e := V_frob K P Q k hp hc 1
  rw [Nat.one_mul] at e
  exact e

end LibLucasFrob

#print axioms LibLucasFrob.V_frob
#print axioms LibLucasFrob.V_p

#print axioms LibLucasFrob.castN_emb
#print axioms LibLucasFrob.pw_mul'

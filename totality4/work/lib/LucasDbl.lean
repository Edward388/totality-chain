/-
  lib/LucasDbl.lean — T46 shared library, cycle 662 (G470): product and doubling formulas for Lucas sequences (in the extension ring R[z]/(z² − Pz + Q) with a root adjoined).

    V_mul   V_{k+n} V_n = V_{k+2n} + Qⁿ V_k
    V_dbl   V_{2n} = V_n² − 2Qⁿ
    U_dbl2  U_{2n} = U_n V_n
    V_emb, U_emb  Lucas sequences of the extension ring gR K P (−Q) = (V_n, 0), (U_n, 0)
  Lean 4 core only, no axioms.
-/
import lib.LucasSeq
import lib.QuadGen

namespace LibLucasDbl
open DetChain LibRing LibLucasSeq LibQuad LibQuadGen

variable {R : Type} (K : CRing R) (P Q : R)

theorem pw_add' {S : Type} (L : CRing S) (a : S) (m : Nat) : ∀ n, pw L a (m + n) = L.mul (pw L a m) (pw L a n)
  | 0 => by show pw L a m = L.mul (pw L a m) L.one; lib_ring
  | n + 1 => by
    show L.mul (pw L a (m + n)) a = L.mul (pw L a m) (L.mul (pw L a n) a)
    rw [pw_add' L a m n]; generalize pw L a m = x; generalize pw L a n = y; lib_ring

theorem mul_pw' {S : Type} (L : CRing S) (a b : S) : ∀ n, pw L (L.mul a b) n = L.mul (pw L a n) (pw L b n)
  | 0 => by show L.one = L.mul L.one L.one; lib_ring
  | n + 1 => by
    show L.mul (pw L (L.mul a b) n) (L.mul a b) = L.mul (L.mul (pw L a n) a) (L.mul (pw L b n) b)
    rw [mul_pw' L a b n]; generalize pw L a n = x; generalize pw L b n = y; lib_ring

abbrev G : CRing (R × R) := gR K P (K.neg Q)

theorem V_emb2 : ∀ n, V (G K P Q) (P, K.zero) (Q, K.zero) n = (V K P Q n, K.zero) ∧
    V (G K P Q) (P, K.zero) (Q, K.zero) (n + 1) = (V K P Q (n + 1), K.zero)
  | 0 => ⟨pext (by show K.add K.one K.one = K.add K.one K.one; rfl) (by show K.add K.zero K.zero = K.zero; lib_ring), rfl⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := V_emb2 n
    refine ⟨b, ?_⟩
    show (G K P Q).add ((G K P Q).mul (P, K.zero) (V (G K P Q) (P, K.zero) (Q, K.zero) (n + 1)))
      ((G K P Q).neg ((G K P Q).mul (Q, K.zero) (V (G K P Q) (P, K.zero) (Q, K.zero) n))) = _
    rw [a, b]
    refine pext ?_ ?_
    · show K.add (K.add (K.mul P (V K P Q (n + 1))) (K.mul (K.neg Q) (K.mul K.zero K.zero)))
        (K.neg (K.add (K.mul Q (V K P Q n)) (K.mul (K.neg Q) (K.mul K.zero K.zero)))) = K.add (K.mul P (V K P Q (n + 1))) (K.neg (K.mul Q (V K P Q n)))
      generalize V K P Q (n + 1) = x; generalize V K P Q n = y; lib_ring
    · show K.add (K.add (K.add (K.mul P K.zero) (K.mul K.zero (V K P Q (n + 1)))) (K.mul P (K.mul K.zero K.zero)))
        (K.neg (K.add (K.add (K.mul Q K.zero) (K.mul K.zero (V K P Q n))) (K.mul P (K.mul K.zero K.zero)))) = K.zero
      generalize V K P Q (n + 1) = x; generalize V K P Q n = y; lib_ring

theorem V_emb (n : Nat) : V (G K P Q) (P, K.zero) (Q, K.zero) n = (V K P Q n, K.zero) := (V_emb2 K P Q n).1

theorem pw_emb (a : R) : ∀ n, pw (G K P Q) (a, K.zero) n = (pw K a n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (G K P Q).mul (pw (G K P Q) (a, K.zero) n) (a, K.zero) = _
    rw [pw_emb a n]
    refine pext ?_ ?_
    · show K.add (K.mul (pw K a n) a) (K.mul (K.neg Q) (K.mul K.zero K.zero)) = K.mul (pw K a n) a
      generalize pw K a n = x; lib_ring
    · show K.add (K.add (K.mul (pw K a n) K.zero) (K.mul K.zero a)) (K.mul P (K.mul K.zero K.zero)) = K.zero
      generalize pw K a n = x; lib_ring

/-- **Product formula:** V_{k+n} V_n = V_{k+2n} + Qⁿ V_k. -/
theorem V_mul (k n : Nat) : K.mul (V K P Q (k + n)) (V K P Q n) = K.add (V K P Q (k + n + n)) (K.mul (pw K Q n) (V K P Q k)) := by
  let z : R × R := (K.zero, K.one)
  let w : R × R := (P, K.neg K.one)
  have hP : (G K P Q).add z w = (P, K.zero) := pext (by show K.add K.zero P = P; lib_ring) (by show K.add K.one (K.neg K.one) = K.zero; lib_ring)
  have hQ : (G K P Q).mul z w = (Q, K.zero) := pext
    (by show K.add (K.mul K.zero P) (K.mul (K.neg Q) (K.mul K.one (K.neg K.one))) = Q; lib_ring)
    (by show K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.one P)) (K.mul P (K.mul K.one (K.neg K.one))) = K.zero; lib_ring)
  have B := fun n => binetV (G K P Q) (P, K.zero) (Q, K.zero) z w hP hQ n
  have e : (G K P Q).mul (V (G K P Q) (P, K.zero) (Q, K.zero) (k + n)) (V (G K P Q) (P, K.zero) (Q, K.zero) n)
      = (G K P Q).add (V (G K P Q) (P, K.zero) (Q, K.zero) (k + n + n)) ((G K P Q).mul (pw (G K P Q) (Q, K.zero) n) (V (G K P Q) (P, K.zero) (Q, K.zero) k)) := by
    rw [← B, ← B, ← B, ← B, ← hQ, mul_pw', pw_add', pw_add', pw_add', pw_add' (G K P Q) w]
    rw [pw_add' (G K P Q) z k n, pw_add' (G K P Q) w k n]
    generalize pw (G K P Q) z k = a; generalize pw (G K P Q) z n = b; generalize pw (G K P Q) w k = c; generalize pw (G K P Q) w n = d
    clear B hP hQ
    generalize G K P Q = L
    lib_ring
  rw [V_emb, V_emb, V_emb, V_emb, pw_emb] at e
  have e1 := congrArg Prod.fst e
  refine Eq.trans ?_ (e1.trans ?_)
  · show _ = K.add (K.mul (V K P Q (k + n)) (V K P Q n)) (K.mul (K.neg Q) (K.mul K.zero K.zero))
    generalize V K P Q (k + n) = x; generalize V K P Q n = y; lib_ring
  · show K.add (V K P Q (k + n + n)) (K.add (K.mul (pw K Q n) (V K P Q k)) (K.mul (K.neg Q) (K.mul K.zero K.zero))) = _
    generalize V K P Q (k + n + n) = x; generalize V K P Q k = y; generalize pw K Q n = q; lib_ring

/-- **Doubling:** V_{2n} = V_n² − 2Qⁿ. -/
theorem V_dbl (n : Nat) : V K P Q (n + n) = sub K (K.mul (V K P Q n) (V K P Q n)) (K.mul (K.add K.one K.one) (pw K Q n)) := by
  have e := V_mul K P Q 0 n
  rw [Nat.zero_add] at e
  rw [e]; show _ = sub K (K.add (V K P Q (n + n)) (K.mul (pw K Q n) (K.add K.one K.one))) _
  generalize V K P Q (n + n) = x; generalize pw K Q n = q; lib_ring

/-- **U_{2n} = U_n V_n.** -/
theorem U_dbl2 : ∀ n, U K P Q (n + n) = K.mul (U K P Q n) (V K P Q n)
  | 0 => by show K.zero = K.mul K.zero (K.add K.one K.one); lib_ring
  | k + 1 => by
    have h1 : U K P Q (k + 1 + (k + 1)) = U K P Q ((k + 1) + k + 1) := by rw [Nat.add_succ]
    rw [h1, U_add, V_U, rec_U K P Q k]
    show sub K (K.mul (K.add (K.mul P (U K P Q (k + 1))) (K.neg (K.mul Q (U K P Q k)))) (U K P Q (k + 1))) (K.mul Q (K.mul (U K P Q (k + 1)) (U K P Q k)))
      = K.mul (U K P Q (k + 1)) (sub K (K.mul (K.add K.one K.one) (K.add (K.mul P (U K P Q (k + 1))) (K.neg (K.mul Q (U K P Q k))))) (K.mul P (U K P Q (k + 1))))
    generalize U K P Q (k + 1) = a; generalize U K P Q k = b; lib_ring

end LibLucasDbl

#print axioms LibLucasDbl.V_mul
#print axioms LibLucasDbl.V_dbl
#print axioms LibLucasDbl.U_dbl2

#print axioms LibLucasDbl.pw_add'
#print axioms LibLucasDbl.mul_pw'
#print axioms LibLucasDbl.V_emb2
#print axioms LibLucasDbl.V_emb
#print axioms LibLucasDbl.pw_emb

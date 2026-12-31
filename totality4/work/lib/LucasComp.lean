/-
  lib/LucasComp.lean — T46 shared library, cycle 667 (G486–G490): composition, power-of-2 iteration, roots and periods of Lucas sequences.

    V_compQ   V_{nm}(P, Q) = V_m(V_n, Qⁿ)
    U_compQ   U_{nm}(P, Q) = U_n · U_m(V_n, Qⁿ)
    it, it_V  it₀ = P, it_{k+1} = it_k² − 2Q^{2^k}  ⇒  it_k = V_{2^k}   (agent1 lang/Two2.it is Q = 1)
    V_root    z + w = P, zw = Q, V_n = 0 ⇒ z^{2n} = −Qⁿ;   U_root  U_n = 0 ⇒ zⁿ = wⁿ
    U_per     U_N = 0, U_{N+1} = 1 ⇒ U_{n+N} = U_n (also for V if V_{N}=2, V_{N+1}=P)
  Lean 4 core only, no axioms.
-/
import lib.SU2Lucas

namespace LibLucasComp
open DetChain LibRing LibLucasSeq LibLucasDbl LibLucasMore

variable {R : Type} (K : CRing R) (P Q : R)

theorem rec_Vn (n : Nat) : Rec K (V K P Q n) (pw K Q n) (fun m => V K P Q (n * m)) := by
  intro m
  show V K P Q (n * m + n + n) = K.add (K.mul (V K P Q n) (V K P Q (n * m + n))) (K.neg (K.mul (pw K Q n) (V K P Q (n * m))))
  have e := V_mul K P Q (n * m) n
  have e' : V K P Q (n * m + n + n) = sub K (K.mul (V K P Q (n * m + n)) (V K P Q n)) (K.mul (pw K Q n) (V K P Q (n * m))) := by
    rw [e]; generalize V K P Q (n * m + n + n) = a; generalize V K P Q (n * m) = b; generalize pw K Q n = q; lib_ring
  rw [e']; generalize V K P Q (n * m + n) = a; generalize V K P Q (n * m) = b; generalize pw K Q n = q; generalize V K P Q n = v; lib_ring

/-- **General composition:** V_{nm}(P, Q) = V_m(V_n, Qⁿ). -/
theorem V_compQ (n m : Nat) : V K P Q (n * m) = V K (V K P Q n) (pw K Q n) m :=
  uniq K (V K P Q n) (pw K Q n) _ _ (rec_Vn K P Q n) (rec_V K _ _) rfl (by show V K P Q (0 + n) = V K P Q n; rw [Nat.zero_add]) m

theorem rec_Un (n : Nat) : Rec K (V K P Q n) (pw K Q n) (fun m => U K P Q (n * m)) := by
  intro m
  show U K P Q (n * m + n + n) = K.add (K.mul (V K P Q n) (U K P Q (n * m + n))) (K.neg (K.mul (pw K Q n) (U K P Q (n * m))))
  have e := U_mul K P Q n (n * m)
  have h1 : n + n * m = n * m + n := Nat.add_comm _ _
  have h2 : n + n + n * m = n * m + n + n := by rw [Nat.add_comm (n + n), Nat.add_assoc]
  rw [h1, h2] at e
  have e' : U K P Q (n * m + n + n) = sub K (K.mul (U K P Q (n * m + n)) (V K P Q n)) (K.mul (pw K Q n) (U K P Q (n * m))) := by
    rw [e]; generalize U K P Q (n * m + n + n) = a; generalize U K P Q (n * m) = b; generalize pw K Q n = q; lib_ring
  rw [e']; generalize U K P Q (n * m + n) = a; generalize U K P Q (n * m) = b; generalize pw K Q n = q; generalize V K P Q n = v; lib_ring

/-- **U composition:** U_{nm}(P, Q) = U_n · U_m(V_n, Qⁿ). -/
theorem U_compQ (n m : Nat) : U K P Q (n * m) = K.mul (U K P Q n) (U K (V K P Q n) (pw K Q n) m) := by
  have hR := rec_lin K (V K P Q n) (pw K Q n) (U K P Q n) K.zero _ _ (rec_U K _ _) (rec_U K _ _)
  have e := uniq K (V K P Q n) (pw K Q n) _ _ (rec_Un K P Q n) hR
    (by show K.zero = K.add (K.mul (U K P Q n) K.zero) (K.mul K.zero K.zero); generalize U K P Q n = u; lib_ring)
    (by show U K P Q (0 + n) = K.add (K.mul (U K P Q n) K.one) (K.mul K.zero K.one); rw [Nat.zero_add]; generalize U K P Q n = u; lib_ring) m
  refine e.trans ?_
  show K.add (K.mul (U K P Q n) (U K (V K P Q n) (pw K Q n) m)) (K.mul K.zero (U K (V K P Q n) (pw K Q n) m)) = _
  generalize U K P Q n = u; generalize U K (V K P Q n) (pw K Q n) m = x; lib_ring

/-- Power-of-2 iteration it₀ = P, it_{k+1} = it_k² − 2Q^{2^k}. -/
def it : Nat → R
  | 0 => P
  | k + 1 => sub K (K.mul (it k) (it k)) (K.mul (K.add K.one K.one) (pw K Q (2 ^ k)))

theorem it_V : ∀ k, it K P Q k = V K P Q (2 ^ k)
  | 0 => rfl
  | k + 1 => by
    show sub K (K.mul (it K P Q k) (it K P Q k)) (K.mul (K.add K.one K.one) (pw K Q (2 ^ k))) = V K P Q (2 ^ (k + 1))
    rw [it_V k, Nat.pow_succ, Nat.mul_two, V_dbl]

/-- **Root criterion (V):** V_n = 0 ⇒ z^{2n} = −Qⁿ. -/
theorem V_root (z w : R) (hP : K.add z w = P) (hQ : K.mul z w = Q) (n : Nat) (h0 : V K P Q n = K.zero) :
    pw K z (n + n) = K.neg (pw K Q n) := by
  have b := binetV K P Q z w hP hQ n
  rw [h0] at b
  rw [pw_add', ← hQ, mul_pw']
  have : pw K z n = K.neg (pw K w n) := by
    have e : pw K z n = K.add (K.add (pw K z n) (pw K w n)) (K.neg (pw K w n)) := by generalize pw K z n = a; generalize pw K w n = c; lib_ring
    rw [e, b]; generalize pw K w n = c; lib_ring
  rw [this]; generalize pw K w n = c; generalize pw K z n = a; lib_ring

/-- **Root criterion (U):** U_n = 0 ⇒ zⁿ = wⁿ. -/
theorem U_root (z w : R) (hP : K.add z w = P) (hQ : K.mul z w = Q) (n : Nat) (h0 : U K P Q n = K.zero) :
    pw K z n = pw K w n := by
  have b := binetU K P Q z w hP hQ n
  rw [h0] at b
  have e : pw K z n = K.add (sub K (pw K z n) (pw K w n)) (pw K w n) := by generalize pw K z n = a; generalize pw K w n = c; lib_ring
  rw [e, ← b]; generalize pw K w n = c; lib_ring

/-- **Period:** U_N = 0, U_{N+1} = 1 ⇒ U_{N+n} = U_n. -/
theorem U_per (N : Nat) (h0 : U K P Q N = K.zero) (h1 : U K P Q (N + 1) = K.one) (n : Nat) : U K P Q (N + n) = U K P Q n :=
  uniq K P Q _ _ (rec_shift K P Q _ (rec_U K P Q) N) (rec_U K P Q) h0 h1 n

theorem V_per (N : Nat) (h0 : V K P Q N = K.add K.one K.one) (h1 : V K P Q (N + 1) = P) (n : Nat) : V K P Q (N + n) = V K P Q n :=
  uniq K P Q _ _ (rec_shift K P Q _ (rec_V K P Q) N) (rec_V K P Q) h0 h1 n

end LibLucasComp

#print axioms LibLucasComp.V_compQ
#print axioms LibLucasComp.U_compQ
#print axioms LibLucasComp.it_V
#print axioms LibLucasComp.V_root
#print axioms LibLucasComp.U_root
#print axioms LibLucasComp.U_per
#print axioms LibLucasComp.V_per

#print axioms LibLucasComp.rec_Vn
#print axioms LibLucasComp.rec_Un

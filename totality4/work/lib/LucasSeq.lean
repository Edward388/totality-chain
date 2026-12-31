/-
  lib/LucasSeq.lean — T46 shared library, cycle 661 (G469): Lucas sequences (generalization of agent1 lang/Cheb, arbitrary Q).

    U P Q, V P Q   U₀ = 0, U₁ = 1, V₀ = 2, V₁ = P, X_{n+2} = P X_{n+1} − Q X_n
    uniq           same recurrence, same X₀, X₁ ⇒ same sequence
    binetV, binetU z + w = P, zw = Q ⇒ zⁿ + wⁿ = V_n, (z − w)U_n = zⁿ − wⁿ
    V_U            V_n = 2U_{n+1} − P U_n
    U_add, V_add   U_{m+n+1} = U_{m+1}U_{n+1} − Q U_m U_n,  V_{m+n+1} = V_{m+1}U_{n+1} − Q V_m U_n
    cassini        U_{n+1}² − U_n U_{n+2} = Qⁿ
    U_dbl          U_{2n+1} = U_{n+1}² − Q U_n²
  Lean 4 core only, no axioms.
-/
import lib.RingTac

namespace LibLucasSeq
open DetChain LibRing

variable {R : Type} (K : CRing R) (P Q : R)

def U : Nat → R
  | 0 => K.zero
  | 1 => K.one
  | n + 2 => K.add (K.mul P (U (n + 1))) (K.neg (K.mul Q (U n)))

def V : Nat → R
  | 0 => K.add K.one K.one
  | 1 => P
  | n + 2 => K.add (K.mul P (V (n + 1))) (K.neg (K.mul Q (V n)))

/-- Recurrence X_{n+2} = P X_{n+1} − Q X_n. -/
def Rec (X : Nat → R) : Prop := ∀ n, X (n + 2) = K.add (K.mul P (X (n + 1))) (K.neg (K.mul Q (X n)))

theorem rec_U : Rec K P Q (U K P Q) := fun _ => rfl
theorem rec_V : Rec K P Q (V K P Q) := fun _ => rfl

theorem rec_shift (X : Nat → R) (h : Rec K P Q X) (c : Nat) : Rec K P Q (fun n => X (c + n)) := fun n => h (c + n)

theorem rec_lin (a b : R) (X Y : Nat → R) (hX : Rec K P Q X) (hY : Rec K P Q Y) :
    Rec K P Q (fun n => K.add (K.mul a (X n)) (K.mul b (Y n))) := by
  intro n
  show K.add (K.mul a (X (n + 2))) (K.mul b (Y (n + 2)))
    = K.add (K.mul P (K.add (K.mul a (X (n + 1))) (K.mul b (Y (n + 1))))) (K.neg (K.mul Q (K.add (K.mul a (X n)) (K.mul b (Y n)))))
  rw [hX n, hY n]; lib_ring

theorem uniq2 (X Y : Nat → R) (hX : Rec K P Q X) (hY : Rec K P Q Y) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) :
    ∀ n, X n = Y n ∧ X (n + 1) = Y (n + 1)
  | 0 => ⟨h0, h1⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := uniq2 X Y hX hY h0 h1 n
    exact ⟨b, by rw [hX n, hY n, a, b]⟩

theorem uniq (X Y : Nat → R) (hX : Rec K P Q X) (hY : Rec K P Q Y) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) (n : Nat) : X n = Y n :=
  (uniq2 K P Q X Y hX hY h0 h1 n).1

theorem rec_pw (z : R) (hz : K.mul z z = K.add (K.mul P z) (K.neg Q)) : Rec K P Q (pw K z) := by
  intro n; show K.mul (K.mul (pw K z n) z) z = K.add (K.mul P (K.mul (pw K z n) z)) (K.neg (K.mul Q (pw K z n)))
  have : K.mul (K.mul (pw K z n) z) z = K.mul (pw K z n) (K.mul z z) := by lib_ring
  rw [this, hz]; lib_ring

/-- **Binet:** z + w = P, zw = Q ⇒ zⁿ + wⁿ = V_n. -/
theorem binetV (z w : R) (hP : K.add z w = P) (hQ : K.mul z w = Q) (n : Nat) : K.add (pw K z n) (pw K w n) = V K P Q n := by
  have hz : K.mul z z = K.add (K.mul P z) (K.neg Q) := by rw [← hP, ← hQ]; lib_ring
  have hw : K.mul w w = K.add (K.mul P w) (K.neg Q) := by rw [← hP, ← hQ]; lib_ring
  have h := rec_lin K P Q K.one K.one _ _ (rec_pw K P Q z hz) (rec_pw K P Q w hw)
  refine Eq.trans ?_ (uniq K P Q _ _ h (rec_V K P Q) (by show K.add (K.mul K.one K.one) (K.mul K.one K.one) = K.add K.one K.one; lib_ring)
    (by show K.add (K.mul K.one (K.mul K.one z)) (K.mul K.one (K.mul K.one w)) = P; rw [← hP]; lib_ring) n)
  show _ = K.add (K.mul K.one (pw K z n)) (K.mul K.one (pw K w n)); lib_ring

/-- **Binet:** (z − w)U_n = zⁿ − wⁿ. -/
theorem binetU (z w : R) (hP : K.add z w = P) (hQ : K.mul z w = Q) (n : Nat) :
    K.mul (sub K z w) (U K P Q n) = sub K (pw K z n) (pw K w n) := by
  have hz : K.mul z z = K.add (K.mul P z) (K.neg Q) := by rw [← hP, ← hQ]; lib_ring
  have hw : K.mul w w = K.add (K.mul P w) (K.neg Q) := by rw [← hP, ← hQ]; lib_ring
  have h := rec_lin K P Q K.one (K.neg K.one) _ _ (rec_pw K P Q z hz) (rec_pw K P Q w hw)
  have hU := rec_lin K P Q (sub K z w) K.zero _ _ (rec_U K P Q) (rec_U K P Q)
  have e := uniq K P Q _ _ hU h (by show K.add (K.mul (sub K z w) K.zero) (K.mul K.zero K.zero) = K.add (K.mul K.one K.one) (K.mul (K.neg K.one) K.one); lib_ring)
    (by show K.add (K.mul (sub K z w) K.one) (K.mul K.zero K.one) = K.add (K.mul K.one (K.mul K.one z)) (K.mul (K.neg K.one) (K.mul K.one w)); lib_ring) n
  have e' : K.add (K.mul (sub K z w) (U K P Q n)) (K.mul K.zero (U K P Q n)) = K.add (K.mul K.one (pw K z n)) (K.mul (K.neg K.one) (pw K w n)) := e
  refine Eq.trans ?_ (e'.trans ?_)
  · generalize U K P Q n = u; lib_ring
  · generalize pw K z n = a; generalize pw K w n = b; lib_ring

theorem V_U (n : Nat) : V K P Q n = sub K (K.mul (K.add K.one K.one) (U K P Q (n + 1))) (K.mul P (U K P Q n)) := by
  have h := rec_lin K P Q (K.add K.one K.one) (K.neg P) _ _ (rec_shift K P Q _ (rec_U K P Q) 1) (rec_U K P Q)
  have e := uniq K P Q _ _ (rec_V K P Q) h
    (by show K.add K.one K.one = K.add (K.mul (K.add K.one K.one) K.one) (K.mul (K.neg P) K.zero); lib_ring)
    (by show P = K.add (K.mul (K.add K.one K.one) (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero)))) (K.mul (K.neg P) K.one); lib_ring) n
  refine e.trans ?_
  show K.add (K.mul (K.add K.one K.one) (U K P Q (1 + n))) (K.mul (K.neg P) (U K P Q n)) = _
  rw [Nat.add_comm 1 n]; generalize U K P Q (n + 1) = a; generalize U K P Q n = b; lib_ring

/-- **Addition formula (U).** -/
theorem U_add (m n : Nat) : U K P Q (m + n + 1)
    = sub K (K.mul (U K P Q (m + 1)) (U K P Q (n + 1))) (K.mul Q (K.mul (U K P Q m) (U K P Q n))) := by
  have hL : Rec K P Q (fun n => U K P Q (m + n + 1)) := fun n => rec_U K P Q (m + n + 1)
  have hR := rec_lin K P Q (U K P Q (m + 1)) (K.neg (K.mul Q (U K P Q m))) _ _ (rec_shift K P Q _ (rec_U K P Q) 1) (rec_U K P Q)
  have e := uniq K P Q _ _ hL hR
    (by show U K P Q (m + 1) = K.add (K.mul (U K P Q (m + 1)) K.one) (K.mul (K.neg (K.mul Q (U K P Q m))) K.zero); lib_ring)
    (by show U K P Q (m + 2) = K.add (K.mul (U K P Q (m + 1)) (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero)))) (K.mul (K.neg (K.mul Q (U K P Q m))) K.one)
        rw [rec_U K P Q m]; lib_ring) n
  refine e.trans ?_
  show K.add (K.mul (U K P Q (m + 1)) (U K P Q (1 + n))) (K.mul (K.neg (K.mul Q (U K P Q m))) (U K P Q n)) = _
  rw [Nat.add_comm 1 n]; generalize U K P Q (n + 1) = a; generalize U K P Q n = b; generalize U K P Q (m + 1) = c; generalize U K P Q m = d; lib_ring

/-- **Addition formula (V).** -/
theorem V_add (m n : Nat) : V K P Q (m + n + 1)
    = sub K (K.mul (V K P Q (m + 1)) (U K P Q (n + 1))) (K.mul Q (K.mul (V K P Q m) (U K P Q n))) := by
  have hL : Rec K P Q (fun n => V K P Q (m + n + 1)) := fun n => rec_V K P Q (m + n + 1)
  have hR := rec_lin K P Q (V K P Q (m + 1)) (K.neg (K.mul Q (V K P Q m))) _ _ (rec_shift K P Q _ (rec_U K P Q) 1) (rec_U K P Q)
  have e := uniq K P Q _ _ hL hR
    (by show V K P Q (m + 1) = K.add (K.mul (V K P Q (m + 1)) K.one) (K.mul (K.neg (K.mul Q (V K P Q m))) K.zero); lib_ring)
    (by show V K P Q (m + 2) = K.add (K.mul (V K P Q (m + 1)) (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero)))) (K.mul (K.neg (K.mul Q (V K P Q m))) K.one)
        rw [rec_V K P Q m]; lib_ring) n
  refine e.trans ?_
  show K.add (K.mul (V K P Q (m + 1)) (U K P Q (1 + n))) (K.mul (K.neg (K.mul Q (V K P Q m))) (U K P Q n)) = _
  rw [Nat.add_comm 1 n]; generalize U K P Q (n + 1) = a; generalize U K P Q n = b; generalize V K P Q (m + 1) = c; generalize V K P Q m = d; lib_ring

/-- **Cassini:** U_{n+1}² − U_n U_{n+2} = Qⁿ. -/
theorem cassini : ∀ n, sub K (K.mul (U K P Q (n + 1)) (U K P Q (n + 1))) (K.mul (U K P Q n) (U K P Q (n + 2))) = pw K Q n
  | 0 => by show sub K (K.mul K.one K.one) (K.mul K.zero (K.add (K.mul P K.one) (K.neg (K.mul Q K.zero)))) = K.one; lib_ring
  | n + 1 => by
    have ih := cassini n
    show sub K (K.mul (U K P Q (n + 2)) (U K P Q (n + 2))) (K.mul (U K P Q (n + 1)) (K.add (K.mul P (U K P Q (n + 2))) (K.neg (K.mul Q (U K P Q (n + 1))))))
      = K.mul (pw K Q n) Q
    rw [← ih, rec_U K P Q n]
    generalize U K P Q (n + 1) = a; generalize U K P Q n = b; lib_ring

theorem U_dbl (n : Nat) : U K P Q (n + n + 1) = sub K (K.mul (U K P Q (n + 1)) (U K P Q (n + 1))) (K.mul Q (K.mul (U K P Q n) (U K P Q n))) :=
  U_add K P Q n n

end LibLucasSeq

#print axioms LibLucasSeq.binetV
#print axioms LibLucasSeq.binetU
#print axioms LibLucasSeq.V_U
#print axioms LibLucasSeq.U_add
#print axioms LibLucasSeq.V_add
#print axioms LibLucasSeq.cassini
#print axioms LibLucasSeq.U_dbl

#print axioms LibLucasSeq.rec_U
#print axioms LibLucasSeq.rec_V
#print axioms LibLucasSeq.rec_shift
#print axioms LibLucasSeq.rec_lin
#print axioms LibLucasSeq.uniq2
#print axioms LibLucasSeq.uniq
#print axioms LibLucasSeq.rec_pw

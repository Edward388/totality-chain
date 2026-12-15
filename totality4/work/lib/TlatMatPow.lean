/-
  lib/TlatMatPow.lean — T46 shared library: the powers of the companion matrix A = (a, −d; 1, 0) of
  x² − a x + d written through t (t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − d t_k; lib/TlatUpClosed) and its
  trace sequence v (lib/TlatVseq), entry by entry, over any commutative ring:
    A^k = (mp k, mq k; mr k, ms k),  mp k = t_{k+1}, mq k = −d t_k, mr k = t_k, ms k = t_{k+1} − a t_k.
    mp_add, mq_add, mr_add, ms_add   A^{m+n} = A^m A^n, one identity per entry
    mdet                             mp k · ms k − mq k · mr k = d^k        (det A^k = (det A)^k)
    mtrace                           mp k + ms k = v_k                      (tr A^k = v_k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVseq

namespace LibTlatMatPow
open DetChain LibRing LibTlatUpClosed LibTlatUpOldComb LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- Entry (1,1) of A^k. -/
def mp (a d : V) (k : Nat) : V := tseq K a d (k + 1)
/-- Entry (1,2) of A^k. -/
def mq (a d : V) (k : Nat) : V := K.neg (K.mul d (tseq K a d k))
/-- Entry (2,1) of A^k. -/
def mr (a d : V) (k : Nat) : V := tseq K a d k
/-- Entry (2,2) of A^k (equal to −d t_{k−1} for k ≥ 1). -/
def ms (a d : V) (k : Nat) : V := K.add (tseq K a d (k + 1)) (K.neg (K.mul a (tseq K a d k)))

/-- **Entry (1,1) of A^{m+n} = A^m A^n.** -/
theorem mp_add (a d : V) (m n : Nat) :
    mp K a d (m + n) = K.add (K.mul (mp K a d m) (mp K a d n)) (K.mul (mq K a d m) (mr K a d n)) := by
  show tseq K a d (m + n + 1) = K.add (K.mul (tseq K a d (m + 1)) (tseq K a d (n + 1)))
    (K.mul (K.neg (K.mul d (tseq K a d m))) (tseq K a d n))
  rw [tseq_add K a d m n]; lib_ring

/-- **Entry (2,1) of A^{m+n} = A^m A^n.** -/
theorem mr_add (a d : V) (m n : Nat) :
    mr K a d (m + n) = K.add (K.mul (mr K a d m) (mp K a d n)) (K.mul (ms K a d m) (mr K a d n)) := by
  show tseq K a d (m + n) = K.add (K.mul (tseq K a d m) (tseq K a d (n + 1)))
    (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) (tseq K a d n))
  refine rec_eq K a d (fun n => tseq K a d (m + n))
    (fun n => K.add (K.mul (tseq K a d m) (tseq K a d (n + 1)))
      (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) (tseq K a d n)))
    (fun k => rfl) (fun k => ?_) ?_ ?_ n
  · show K.add (K.mul (tseq K a d m) (K.add (K.mul a (tseq K a d (k + 1 + 1))) (K.neg (K.mul d (tseq K a d (k + 1))))))
        (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))))
      = K.add (K.mul a (K.add (K.mul (tseq K a d m) (tseq K a d (k + 1 + 1)))
            (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) (tseq K a d (k + 1)))))
          (K.neg (K.mul d (K.add (K.mul (tseq K a d m) (tseq K a d (k + 1)))
            (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) (tseq K a d k)))))
    lib_ring
  · show tseq K a d m = K.add (K.mul (tseq K a d m) K.one)
      (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) K.zero)
    lib_ring
  · show tseq K a d (m + 1) = K.add (K.mul (tseq K a d m) (K.add (K.mul a K.one) (K.neg (K.mul d K.zero))))
      (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) K.one)
    lib_ring

/-- **Entry (1,2) of A^{m+n} = A^m A^n.** -/
theorem mq_add (a d : V) (m n : Nat) :
    mq K a d (m + n) = K.add (K.mul (mp K a d m) (mq K a d n)) (K.mul (mq K a d m) (ms K a d n)) := by
  have e : m + n = n + m := by lib_nat
  have h := mr_add K a d n m
  show K.neg (K.mul d (tseq K a d (m + n))) = _
  rw [e]
  show K.neg (K.mul d (mr K a d (n + m))) = K.add (K.mul (tseq K a d (m + 1)) (K.neg (K.mul d (tseq K a d n))))
    (K.mul (K.neg (K.mul d (tseq K a d m))) (K.add (tseq K a d (n + 1)) (K.neg (K.mul a (tseq K a d n)))))
  rw [h]
  show K.neg (K.mul d (K.add (K.mul (tseq K a d n) (tseq K a d (m + 1)))
      (K.mul (K.add (tseq K a d (n + 1)) (K.neg (K.mul a (tseq K a d n)))) (tseq K a d m)))) = _
  lib_ring

/-- **Entry (2,2) of A^{m+n} = A^m A^n.** -/
theorem ms_add (a d : V) (m n : Nat) :
    ms K a d (m + n) = K.add (K.mul (mr K a d m) (mq K a d n)) (K.mul (ms K a d m) (ms K a d n)) := by
  have hp := mp_add K a d m n
  have hr := mr_add K a d m n
  show K.add (tseq K a d (m + n + 1)) (K.neg (K.mul a (tseq K a d (m + n)))) = _
  show K.add (mp K a d (m + n)) (K.neg (K.mul a (mr K a d (m + n)))) = _
  rw [hp, hr]
  show K.add (K.add (K.mul (tseq K a d (m + 1)) (tseq K a d (n + 1))) (K.mul (K.neg (K.mul d (tseq K a d m))) (tseq K a d n)))
      (K.neg (K.mul a (K.add (K.mul (tseq K a d m) (tseq K a d (n + 1)))
        (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m)))) (tseq K a d n)))))
    = K.add (K.mul (tseq K a d m) (K.neg (K.mul d (tseq K a d n))))
      (K.mul (K.add (tseq K a d (m + 1)) (K.neg (K.mul a (tseq K a d m))))
        (K.add (tseq K a d (n + 1)) (K.neg (K.mul a (tseq K a d n)))))
  lib_ring

/-- **det A^k = d^k.** -/
theorem mdet (a d : V) (k : Nat) :
    K.add (K.mul (mp K a d k) (ms K a d k)) (K.neg (K.mul (mq K a d k) (mr K a d k)))
      = LibTlatUpPow.pw K d k := by
  rw [← tseq_cassini K a d k]
  show K.add (K.mul (tseq K a d (k + 1)) (K.add (tseq K a d (k + 1)) (K.neg (K.mul a (tseq K a d k)))))
      (K.neg (K.mul (K.neg (K.mul d (tseq K a d k))) (tseq K a d k)))
    = K.add (K.mul (tseq K a d (k + 1)) (tseq K a d (k + 1)))
      (K.neg (K.mul (K.add (K.mul a (tseq K a d (k + 1))) (K.neg (K.mul d (tseq K a d k)))) (tseq K a d k)))
  lib_ring

/-- **tr A^k = v_k.** -/
theorem mtrace (a d : V) (k : Nat) : K.add (mp K a d k) (ms K a d k) = vseq K a d k := by
  rw [vseq_t K a d k]
  show K.add (tseq K a d (k + 1)) (K.add (tseq K a d (k + 1)) (K.neg (K.mul a (tseq K a d k)))) = _
  lib_ring
end

end LibTlatMatPow

#print axioms LibTlatMatPow.mp_add
#print axioms LibTlatMatPow.mr_add
#print axioms LibTlatMatPow.mq_add
#print axioms LibTlatMatPow.ms_add
#print axioms LibTlatMatPow.mdet
#print axioms LibTlatMatPow.mtrace

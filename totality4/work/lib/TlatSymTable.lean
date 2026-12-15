/-
  lib/TlatSymTable.lean — T46 shared library: the recursion in m for the Sym^m trace sequence of lib/TlatSymTrace
  (st a d m k = t_{m+1}(v_k, d^k)) and the closed forms for m ≤ 5 in v_k and d^k.
    st_rec    st(m+2) = v_k st(m+1) − d^k st(m)      (the ladder in m)
    st2_val   st(2) = v_k² − d^k
    st3_val   st(3) = v_k³ − 2 d^k v_k
    st4_val   st(4) = v_k⁴ − 3 d^k v_k² + (d^k)²
    st5_val   st(5) = v_k⁵ − 4 d^k v_k³ + 3 (d^k)² v_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymCG

namespace LibTlatSymTable
open DetChain LibRing LibTlatUpClosed LibTlatVseq LibTlatSymTrace

section
variable {V : Type} (K : CRing V)

/-- **The ladder in m.** -/
theorem st_rec (a d : V) (m k : Nat) :
    st K a d (m + 2) k = K.add (K.mul (vseq K a d k) (st K a d (m + 1) k))
      (K.neg (K.mul (LibTlatUpPow.pw K d k) (st K a d m k))) := rfl

theorem st2_val (a d : V) (k : Nat) :
    st K a d 2 k = K.add (K.mul (vseq K a d k) (vseq K a d k)) (K.neg (LibTlatUpPow.pw K d k)) := by
  rw [st_w K a d k]; exact LibTlatSymGen.sym2_as_t K a d k

theorem st3_val (a d : V) (k : Nat) :
    st K a d 3 k = K.add (K.mul (vseq K a d k) (K.mul (vseq K a d k) (vseq K a d k)))
      (K.neg (K.mul (K.add K.one K.one) (K.mul (LibTlatUpPow.pw K d k) (vseq K a d k)))) := by
  rw [st_u K a d k]; exact LibTlatSymGen.sym3_as_t K a d k

theorem st4_val (a d : V) (k : Nat) :
    st K a d 4 k
      = K.add (K.add (K.mul (K.mul (vseq K a d k) (vseq K a d k)) (K.mul (vseq K a d k) (vseq K a d k)))
          (K.neg (K.mul (K.add (K.add K.one K.one) K.one)
            (K.mul (LibTlatUpPow.pw K d k) (K.mul (vseq K a d k) (vseq K a d k))))))
        (K.mul (LibTlatUpPow.pw K d k) (LibTlatUpPow.pw K d k)) := by
  rw [st_rec K a d 2 k, st3_val K a d k, st2_val K a d k]
  lib_ring

theorem st5_val (a d : V) (k : Nat) :
    st K a d 5 k
      = K.add (K.add (K.mul (vseq K a d k)
            (K.mul (K.mul (vseq K a d k) (vseq K a d k)) (K.mul (vseq K a d k) (vseq K a d k))))
          (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one)
            (K.mul (LibTlatUpPow.pw K d k) (K.mul (vseq K a d k) (K.mul (vseq K a d k) (vseq K a d k)))))))
        (K.mul (K.add (K.add K.one K.one) K.one)
          (K.mul (K.mul (LibTlatUpPow.pw K d k) (LibTlatUpPow.pw K d k)) (vseq K a d k))) := by
  rw [st_rec K a d 3 k, st4_val K a d k, st3_val K a d k]
  lib_ring
end

end LibTlatSymTable

#print axioms LibTlatSymTable.st_rec
#print axioms LibTlatSymTable.st2_val
#print axioms LibTlatSymTable.st3_val
#print axioms LibTlatSymTable.st4_val
#print axioms LibTlatSymTable.st5_val

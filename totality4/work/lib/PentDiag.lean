/-
  lib/PentDiag.lean — T46 shared library (G1082b): diagonals of the finite pentagonal double sum.

  Any commutative ring, x = t³, aP i = x^{tri i}[N;i]_x (−t²)ⁱ, bP j = x^{tri j}[N;j]_x (−t)ʲ (PentRothe):
    diagP N k = Σ_{b≤N} aP(b+k) bP(b),   diagM N k = Σ_{a≤N} aP(a) bP(a+k+1)
    diagP_eq     tᵏ · diagP N k = (−1)ᵏ · corrS x N k
    diagM_eq     t^{2k+2} · diagM N k = (−1)^{k+1} · corrS x N (k+1)          (corrS from LibShiftTrunc)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentRothe
import lib.ShiftTrunc
import lib.LinCombZ

namespace LibPentDiag
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibQPoch LibMacMahon LibPentSplit LibPentRothe LibShiftTrunc

variable {R : Type} (K : CRing R)

def aP (t : R) (N i : Nat) : R := K.mul (K.mul (pw K (pw K t 3) (tri i)) (gb K (pw K t 3) N i)) (pw K (K.neg (K.mul t t)) i)
def bP (t : R) (N j : Nat) : R := K.mul (K.mul (pw K (pw K t 3) (tri j)) (gb K (pw K t 3) N j)) (pw K (K.neg t) j)

def diagP (t : R) (N k : Nat) : R := sum (toSemi K) (fun b => K.mul (aP K t N (b + k)) (bP K t N b)) (rng (N + 1))
def diagM (t : R) (N k : Nat) : R := sum (toSemi K) (fun a => K.mul (aP K t N a) (bP K t N (a + k + 1))) (rng (N + 1))

theorem pw_negsq (s : R) (i : Nat) : pw K (K.neg (K.mul s s)) i = K.mul (pw K (K.neg K.one) i) (K.mul (pw K s i) (pw K s i)) := by
  rw [show K.neg (K.mul s s) = K.mul (K.neg K.one) (K.mul s s) by lib_ring, pw_mul', pw_mul']
theorem pw_neg1 (s : R) (i : Nat) : pw K (K.neg s) i = K.mul (pw K (K.neg K.one) i) (pw K s i) := by
  rw [show K.neg s = K.mul (K.neg K.one) s by lib_ring, pw_mul']
theorem pw_cube (s : R) (m : Nat) : pw K (pw K s 3) m = K.mul (pw K s m) (K.mul (pw K s m) (pw K s m)) := by
  rw [show pw K s 3 = K.mul s (K.mul s s) by show K.mul (K.mul (K.mul K.one s) s) s = _; lib_ring, pw_mul', pw_mul']
theorem sgn_sq : ∀ b, K.mul (pw K (K.neg K.one) b) (pw K (K.neg K.one) b) = (K.one : R)
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | b + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) b) (K.neg K.one)) (K.mul (pw K (K.neg K.one) b) (K.neg K.one)) = K.one
    have h := sgn_sq b
    rw [show K.mul (K.mul (pw K (K.neg K.one) b) (K.neg K.one)) (K.mul (pw K (K.neg K.one) b) (K.neg K.one))
        = K.mul (pw K (K.neg K.one) b) (pw K (K.neg K.one) b) by lib_ring, h]

theorem termP (t : R) (N b k : Nat) :
    K.mul (pw K t k) (K.mul (aP K t N (b + k)) (bP K t N b))
      = K.mul (pw K (K.neg K.one) k)
          (K.mul (pw K (pw K t 3) (tri (b + k) + (b + k) + tri b)) (K.mul (gb K (pw K t 3) N (b + k)) (gb K (pw K t 3) N b))) := by
  unfold aP bP
  have e1 : pw K (K.neg (K.mul t t)) (b + k) = K.mul (pw K (K.neg K.one) (b + k)) (K.mul (pw K t (b + k)) (pw K t (b + k))) := pw_negsq K t (b + k)
  have e2 : pw K (K.neg t) b = K.mul (pw K (K.neg K.one) b) (pw K t b) := pw_neg1 K t b
  have e3 : pw K (pw K t 3) (tri (b + k) + (b + k) + tri b)
      = K.mul (K.mul (pw K (pw K t 3) (tri (b + k))) (pw K (pw K t 3) (b + k))) (pw K (pw K t 3) (tri b)) := by
    rw [pw_add' K (pw K t 3) (tri (b + k) + (b + k)), pw_add' K (pw K t 3) (tri (b + k))]
  have e4 : pw K (pw K t 3) (b + k) = K.mul (pw K t (b + k)) (K.mul (pw K t (b + k)) (pw K t (b + k))) := pw_cube K t (b + k)
  have e5 : pw K t (b + k) = K.mul (pw K t b) (pw K t k) := pw_add' K t b k
  have e6 : pw K (K.neg K.one) (b + k) = K.mul (pw K (K.neg K.one) b) (pw K (K.neg K.one) k) := pw_add' K (K.neg K.one) b k
  rw [e1, e2, e3, e4, e5, e6]
  have hs := sgn_sq K b
  lib_lcz K [hs] [K.mul (K.mul (pw K (pw K t 3) (tri (b + k))) (pw K (pw K t 3) (tri b)))
      (K.mul (K.mul (gb K (pw K t 3) N (b + k)) (gb K (pw K t 3) N b))
        (K.mul (pw K (K.neg K.one) k) (K.mul (K.mul (pw K t b) (pw K t k)) (K.mul (K.mul (pw K t b) (pw K t k)) (K.mul (pw K t b) (pw K t k))))))]

theorem termM (t : R) (N a k : Nat) :
    K.mul (pw K t (k + k + 2)) (K.mul (aP K t N a) (bP K t N (a + k + 1)))
      = K.mul (pw K (K.neg K.one) (k + 1))
          (K.mul (pw K (pw K t 3) (tri (a + (k + 1)) + (a + (k + 1)) + tri a)) (K.mul (gb K (pw K t 3) N (a + (k + 1))) (gb K (pw K t 3) N a))) := by
  unfold aP bP
  rw [show a + k + 1 = a + (k + 1) from rfl]
  have e1 : pw K (K.neg (K.mul t t)) a = K.mul (pw K (K.neg K.one) a) (K.mul (pw K t a) (pw K t a)) := pw_negsq K t a
  have e2 : pw K (K.neg t) (a + (k + 1)) = K.mul (pw K (K.neg K.one) (a + (k + 1))) (pw K t (a + (k + 1))) := pw_neg1 K t (a + (k + 1))
  have e3 : pw K (pw K t 3) (tri (a + (k + 1)) + (a + (k + 1)) + tri a)
      = K.mul (K.mul (pw K (pw K t 3) (tri (a + (k + 1)))) (pw K (pw K t 3) (a + (k + 1)))) (pw K (pw K t 3) (tri a)) := by
    rw [pw_add' K (pw K t 3) (tri (a + (k + 1)) + (a + (k + 1))), pw_add' K (pw K t 3) (tri (a + (k + 1)))]
  have e4 : pw K (pw K t 3) (a + (k + 1)) = K.mul (pw K t (a + (k + 1))) (K.mul (pw K t (a + (k + 1))) (pw K t (a + (k + 1)))) := pw_cube K t (a + (k + 1))
  have e5 : pw K t (a + (k + 1)) = K.mul (pw K t a) (pw K t (k + 1)) := pw_add' K t a (k + 1)
  have e6 : pw K (K.neg K.one) (a + (k + 1)) = K.mul (pw K (K.neg K.one) a) (pw K (K.neg K.one) (k + 1)) := pw_add' K (K.neg K.one) a (k + 1)
  have e7 : pw K t (k + k + 2) = K.mul (pw K t (k + 1)) (pw K t (k + 1)) := by
    rw [show k + k + 2 = (k + 1) + (k + 1) by lib_nat]; exact pw_add' K t (k + 1) (k + 1)
  rw [e1, e2, e3, e4, e5, e6, e7]
  have hs := sgn_sq K a
  lib_lcz K [hs] [K.mul (K.mul (pw K (pw K t 3) (tri (a + (k + 1)))) (pw K (pw K t 3) (tri a)))
      (K.mul (K.mul (gb K (pw K t 3) N (a + (k + 1))) (gb K (pw K t 3) N a))
        (K.mul (pw K (K.neg K.one) (k + 1)) (K.mul (K.mul (pw K t a) (pw K t (k + 1))) (K.mul (K.mul (pw K t a) (pw K t (k + 1))) (K.mul (pw K t a) (pw K t (k + 1)))))))]

theorem diagP_eq (t : R) (N k : Nat) :
    K.mul (pw K t k) (diagP K t N k) = K.mul (pw K (K.neg K.one) k) (corrS K (pw K t 3) N k) := by
  unfold diagP corrS
  exact (mul_sum (toSemi K) _ _ _).trans ((sum_ext (toSemi K) _ _ (fun b => termP K t N b k) _).trans (mul_sum (toSemi K) _ _ _).symm)

theorem diagM_eq (t : R) (N k : Nat) :
    K.mul (pw K t (k + k + 2)) (diagM K t N k) = K.mul (pw K (K.neg K.one) (k + 1)) (corrS K (pw K t 3) N (k + 1)) := by
  unfold diagM corrS
  exact (mul_sum (toSemi K) _ _ _).trans ((sum_ext (toSemi K) _ _ (fun a => termM K t N a k) _).trans (mul_sum (toSemi K) _ _ _).symm)

end LibPentDiag

#print axioms LibPentDiag.termP
#print axioms LibPentDiag.termM
#print axioms LibPentDiag.diagP_eq
#print axioms LibPentDiag.diagM_eq

#print axioms LibPentDiag.pw_negsq
#print axioms LibPentDiag.pw_neg1
#print axioms LibPentDiag.pw_cube
#print axioms LibPentDiag.sgn_sq

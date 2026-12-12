/-
  ym/Fischer — T45, G35b-1: the Fischer kernel of SU(2). For g = (a, b), h = (c, d) (complex pairs),
    Re((a c̄ + b d̄)ⁿ) = Σ_{k ≤ n} C(n,k) (Re m_k(g) Re m_k(h) + Im m_k(g) Im m_k(h)),   m_k(g) = a^k b^{n−k},
  a Gram kernel with nonnegative weights C(n,k) (binomial theorem LibBinom.binom over CxRing). Lean 4 core only, no axioms.
-/
import ym.CxRing
import lib.Binom

namespace Fischer

open YMChain CxPair LibRing LibSum

variable {R : Type} (K : DetChain.CRing R)

abbrev CK := CxRing.ring K

theorem pw_mul_conj (z w : Cx R) : ∀ k,
    pw (CK K) (cmul K z (cconj K w)) k = cmul K (pw (CK K) z k) (cconj K (pw (CK K) w k))
  | 0 => by
    show ((K.one, K.zero) : Cx R) = cmul K (K.one, K.zero) (cconj K (K.one, K.zero))
    dsimp only [cmul, cconj]; congr 1 <;> lib_ring
  | k + 1 => by
    show cmul K (pw (CK K) (cmul K z (cconj K w)) k) (cmul K z (cconj K w))
      = cmul K (cmul K (pw (CK K) z k) z) (cconj K (cmul K (pw (CK K) w k) w))
    rw [pw_mul_conj z w k]
    generalize pw (CK K) z k = P; generalize pw (CK K) w k = Q
    dsimp only [cmul, cconj]; congr 1 <;> lib_ring

theorem castN_cx : ∀ n, castN (CK K) n = (castN K n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show cadd K (K.one, K.zero) (castN (CK K) n) = (K.add K.one (castN K n), K.zero)
    rw [castN_cx n]; dsimp only [cadd]; congr 1; lib_ring

theorem re_sum (f : Nat → Cx R) : ∀ l : List Nat,
    (sum (toSemi (CK K)) f l).1 = sum (toSemi K) (fun k => (f k).1) l
  | [] => rfl
  | k :: l => by
    show (cadd K (f k) (sum (toSemi (CK K)) f l)).1 = K.add (f k).1 (sum (toSemi K) (fun k => (f k).1) l)
    rw [← re_sum f l]; rfl

/-- monomial m_k(g) = a^k b^{n−k} -/
def mono (n k : Nat) (g : SU R) : Cx R := cmul K (pw (CK K) g.1 k) (pw (CK K) g.2 (n - k))

/-- the Fischer term: C(n,k)·Re(m_k(g) conj m_k(h)) -/
def fterm (n : Nat) (g h : SU R) (k : Nat) : R :=
  K.mul (castN K (LibBinom.C n k))
    (K.add (K.mul (mono K n k g).1 (mono K n k h).1) (K.mul (mono K n k g).2 (mono K n k h).2))

/-- **Fischer kernel as a Gram sum.** -/
theorem fischer (n : Nat) (g h : SU R) :
    (pw (CK K) (cadd K (cmul K g.1 (cconj K h.1)) (cmul K g.2 (cconj K h.2))) n).1
      = sum (toSemi K) (fterm K n g h) (rng (n + 1)) := by
  have b := LibBinom.binom (CK K) (cmul K g.1 (cconj K h.1)) (cmul K g.2 (cconj K h.2)) n
  have b' : pw (CK K) (cadd K (cmul K g.1 (cconj K h.1)) (cmul K g.2 (cconj K h.2))) n
      = sum (toSemi (CK K)) (LibBinom.T (CK K) (cmul K g.1 (cconj K h.1)) (cmul K g.2 (cconj K h.2)) n) (rng (n + 1)) := b
  rw [b', re_sum]
  apply sum_ext
  intro k
  show (cmul K (castN (CK K) (LibBinom.C n k)) (cmul K (pw (CK K) (cmul K g.1 (cconj K h.1)) k)
    (pw (CK K) (cmul K g.2 (cconj K h.2)) (n - k)))).1 = fterm K n g h k
  rw [pw_mul_conj, pw_mul_conj, castN_cx]
  unfold fterm mono
  generalize pw (CK K) g.1 k = A; generalize pw (CK K) h.1 k = B
  generalize pw (CK K) g.2 (n - k) = C; generalize pw (CK K) h.2 (n - k) = D
  dsimp only [cmul, cconj]; lib_ring

end Fischer

#print axioms Fischer.pw_mul_conj
#print axioms Fischer.castN_cx
#print axioms Fischer.re_sum
#print axioms Fischer.fischer

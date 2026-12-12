/-
  bsd/PtCert.lean — T39 (goal G289e-6f): certificates for explicit rational points of E_42486 without evaluating normQ
  (lib/RatBase normalizes with a unary remainder, so large literals are never reduced): a point is given as a structure
  ⟨num, den, _, red⟩ with a Bezout certificate for red, and the curve equation and the class are integer identities.
    mkQ             ⟨n, d⟩ with u·|n| + v·d = 1
    onE_of_int      r²·q³ = s²·p(p² − n²q²)  ⇒  OnE (p/q) (r/s)
    hc_of_int       x = cls β₁·s², x − n = cls β₂·r² as integer identities  ⇒  HC x β₁ β₂
  Lean 4 core plus bsd/TransStep, bsd/IntModel.
-/
import bsd.TransStep

namespace PtCert
open DetChain LibRing LibRat LibInt QModel QCls B5S TransStep

def mkQ (n : Int) (d : Nat) (hd : 0 < d) (u v : Int)
    (h : u * Int.ofNat (absN n) + v * Int.ofNat d = 1) : Q := ⟨n, d, hd, IntModel.cop_of_bez h⟩

/-- the reverse of QModel.int_id, with a symbolic N -/
theorem int_id_rev (N p q r s P Q' : Int)
    (h : r * r * (q * q * q) = s * s * (p * (p * p - N * N * (q * q))))
    (hQ : Q' = q * 1 * (q * 1) * (q * 1)) (hP : P = s * s) :
    r * r * Q' = (p * 1 + -0 * q) * (p * 1 + -N * q) * (p * 1 + - -N * q) * P := by
  rw [hQ, hP]
  exact of_lin h (c := 1) (by lib_int)

theorem onE_of_int (x y : Q)
    (h : y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den * Int.ofNat x.den)
      = Int.ofNat y.den * Int.ofNat y.den
        * (x.num * (x.num * x.num - 42486 * 42486 * (Int.ofNat x.den * Int.ofNat x.den)))) : OnE x y := by
  show ratR.mul y y = ratR.mul (ratR.mul (LibRing.sub ratR x zeroQ) (LibRing.sub ratR x nQ)) (LibRing.sub ratR x (negQ nQ))
  have hr : ratR.mul (ratR.mul (LibRing.sub ratR x zeroQ) (LibRing.sub ratR x nQ)) (LibRing.sub ratR x (negQ nQ))
      = normQ ((x.num * Int.ofNat 1 + -0 * Int.ofNat x.den) * (x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den)
          * (x.num * Int.ofNat 1 + - -42486 * Int.ofNat x.den))
          (x.den * 1 * (x.den * 1) * (x.den * 1))
          (mul_pos' (mul_pos' (mul_pos' x.den_pos one_pos') (mul_pos' x.den_pos one_pos')) (mul_pos' x.den_pos one_pos')) :=
    (congr (congrArg ratR.mul (congr (congrArg ratR.mul (e_zero x)) (e_n x))) (e_mn x)).trans
      ((congrArg (fun t => ratR.mul t _) (rmul _ _ _ _ _ _)).trans (rmul _ _ _ _ _ _))
  rw [e_yy y, hr]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  exact int_id_rev 42486 x.num (Int.ofNat x.den) y.num (Int.ofNat y.den) _ _ h (by lib_int) (by lib_int)

/-- symbolic n (a literal 42486 inside lib_int overflows the kernel recursion depth) -/
theorem sub_den (n X D : Int) (k : Nat) :
    (X * Int.ofNat 1 + -n * D) * Int.ofNat (1 * (k * k)) = (X - n * D) * (Int.ofNat k * Int.ofNat k) := by lib_int

theorem hc_of_int (x s r : Q) (β1 β2 : B5) (hs : s.num ≠ 0) (hr : r.num ≠ 0)
    (h1 : x.num * (Int.ofNat s.den * Int.ofNat s.den) = β1.cls * (s.num * s.num) * Int.ofNat x.den)
    (h2 : (x.num - 42486 * Int.ofNat x.den) * (Int.ofNat r.den * Int.ofNat r.den)
      = β2.cls * (r.num * r.num) * Int.ofNat x.den) : HC x β1 β2 := by
  unfold HC HasCls
  refine ⟨s, r, ?_, ?_, ?_, ?_⟩
  · intro h0; exact hs (num_eq_zero_of s h0)
  · intro h0; exact hr (num_eq_zero_of r h0)
  · calc x = normQ x.num x.den x.den_pos := self_norm x
      _ = normQ (β1.cls * (s.num * s.num)) (1 * (s.den * s.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' s.den_pos s.den_pos)) :=
          (normQ_eq_iff _ _ _ _ _ _).2 (by rw [← h1]; lib_int)
      _ = ratR.mul (cq β1) (normQ (s.num * s.num) (s.den * s.den) (mul_pos' s.den_pos s.den_pos)) :=
          (rmul β1.cls (s.num * s.num) 1 (s.den * s.den) (Nat.succ_pos 0) (mul_pos' s.den_pos s.den_pos)).symm
      _ = ratR.mul (cq β1) (ratR.mul s s) := congrArg (ratR.mul (cq β1)) (e_yy s).symm
  · calc LibRing.sub ratR x nQ
        = normQ (x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') := e_n x
      _ = normQ (β2.cls * (r.num * r.num)) (1 * (r.den * r.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' r.den_pos r.den_pos)) := by
          apply (normQ_eq_iff _ _ _ _ _ _).2
          have e : (x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den) * Int.ofNat (1 * (r.den * r.den))
              = (x.num - 42486 * Int.ofNat x.den) * (Int.ofNat r.den * Int.ofNat r.den) :=
            sub_den 42486 x.num (Int.ofNat x.den) r.den
          rw [e, h2]; lib_int
      _ = ratR.mul (cq β2) (normQ (r.num * r.num) (r.den * r.den) (mul_pos' r.den_pos r.den_pos)) :=
          (rmul β2.cls (r.num * r.num) 1 (r.den * r.den) (Nat.succ_pos 0) (mul_pos' r.den_pos r.den_pos)).symm
      _ = ratR.mul (cq β2) (ratR.mul r r) := congrArg (ratR.mul (cq β2)) (e_yy r).symm

end PtCert

#print axioms PtCert.int_id_rev
#print axioms PtCert.onE_of_int
#print axioms PtCert.sub_den
#print axioms PtCert.hc_of_int

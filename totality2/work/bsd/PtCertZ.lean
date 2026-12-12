/-
  bsd/PtCertZ.lean — T39 (goal G289f-4h-5e, tool): certificates for explicit rational points of E_N, N an integer
  (bsd/PtCert and bsd/TransPts are the case N = 42486), as integer identities checked by rfl at each instance.
    onE_of_intZ    r²·q³ = s²·p(p² − N²q²)  ⇒  OnEn (nz N) (p/q) (r/s)
    nd_ofZ         p, p − Nq, p + Nq nonzero (pattern-matched zero test)  ⇒  NDn (nz N) (p/q)
    hc_of_intZ     x = cls₁·s², x − N = cls₂·r² as integer identities  ⇒  HCn (nz N) ps x
  Lean 4 core plus bsd/PtCert, bsd/TransPts, bsd/QModelZ, bsd/TransStepL.
-/
import bsd.PtCert
import bsd.TransPts
import bsd.QModelZ
import bsd.TransStepL

namespace PtCertZ
open DetChain LibRing LibRat LibInt QModel QCls B5S TransStep PtCert QModelN QModelZ SqUniqueL TransStepL

theorem onE_of_intZ (N : Int) (x y : Q)
    (h : y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den * Int.ofNat x.den)
      = Int.ofNat y.den * Int.ofNat y.den
        * (x.num * (x.num * x.num - N * N * (Int.ofNat x.den * Int.ofNat x.den)))) : OnEn (nz N) x y := by
  show ratR.mul y y = ratR.mul (ratR.mul (LibRing.sub ratR x zeroQ) (LibRing.sub ratR x (nz N))) (LibRing.sub ratR x (negQ (nz N)))
  have hr : ratR.mul (ratR.mul (LibRing.sub ratR x zeroQ) (LibRing.sub ratR x (nz N))) (LibRing.sub ratR x (negQ (nz N)))
      = normQ ((x.num * Int.ofNat 1 + -0 * Int.ofNat x.den) * (x.num * Int.ofNat 1 + -N * Int.ofNat x.den)
          * (x.num * Int.ofNat 1 + - -N * Int.ofNat x.den))
          (x.den * 1 * (x.den * 1) * (x.den * 1))
          (mul_pos' (mul_pos' (mul_pos' x.den_pos one_pos') (mul_pos' x.den_pos one_pos')) (mul_pos' x.den_pos one_pos')) :=
    (congr (congrArg ratR.mul (congr (congrArg ratR.mul (e_zero x)) (e_nz x N))) (e_mnz x N)).trans
      ((congrArg (fun t => ratR.mul t _) (rmul _ _ _ _ _ _)).trans (rmul _ _ _ _ _ _))
  rw [e_yy y, hr]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  exact int_id_rev N x.num (Int.ofNat x.den) y.num (Int.ofNat y.den) _ _ h (by lib_int) (by lib_int)

theorem nd_ofZ (N : Int) (x : Q) (h0 : TransPts.isZ x.num = false)
    (h1 : TransPts.isZ (x.num * Int.ofNat 1 + -N * Int.ofNat x.den) = false)
    (h2 : TransPts.isZ (x.num * Int.ofNat 1 + - -N * Int.ofNat x.den) = false) : NDn (nz N) x := by
  refine ⟨TransStep2.ne_of_num (TransPts.nz _ h0), ?_, ?_⟩
  · rw [e_nz x N]; exact normQ_ne_zero _ (TransPts.nz _ h1)
  · rw [e_mnz x N]; exact normQ_ne_zero _ (TransPts.nz _ h2)

theorem hc_of_intZ (N : Int) (ps : List Nat) (x s r : Q) (s1 : Bool) (b1 : List Bool) (s2 : Bool) (b2 : List Bool) (hs : s.num ≠ 0) (hr : r.num ≠ 0)
    (h1 : x.num * (Int.ofNat s.den * Int.ofNat s.den) = clsL s1 ps b1 * (s.num * s.num) * Int.ofNat x.den)
    (h2 : (x.num - N * Int.ofNat x.den) * (Int.ofNat r.den * Int.ofNat r.den)
      = clsL s2 ps b2 * (r.num * r.num) * Int.ofNat x.den) : HCn (nz N) ps x s1 b1 s2 b2 := by
  unfold HCn
  refine ⟨s, r, ?_, ?_, ?_, ?_⟩
  · intro h0; exact hs (num_eq_zero_of s h0)
  · intro h0; exact hr (num_eq_zero_of r h0)
  · calc x = normQ x.num x.den x.den_pos := self_norm x
      _ = normQ (clsL s1 ps b1 * (s.num * s.num)) (1 * (s.den * s.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' s.den_pos s.den_pos)) :=
          (normQ_eq_iff _ _ _ _ _ _).2 (by rw [← h1]; lib_int)
      _ = ratR.mul (cqL ps s1 b1) (normQ (s.num * s.num) (s.den * s.den) (mul_pos' s.den_pos s.den_pos)) :=
          (rmul (clsL s1 ps b1) (s.num * s.num) 1 (s.den * s.den) (Nat.succ_pos 0) (mul_pos' s.den_pos s.den_pos)).symm
      _ = ratR.mul (cqL ps s1 b1) (ratR.mul s s) := congrArg (ratR.mul (cqL ps s1 b1)) (e_yy s).symm
  · calc LibRing.sub ratR x (nz N)
        = normQ (x.num * Int.ofNat 1 + -N * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') := e_nz x N
      _ = normQ (clsL s2 ps b2 * (r.num * r.num)) (1 * (r.den * r.den)) (mul_pos' (Nat.succ_pos 0) (mul_pos' r.den_pos r.den_pos)) := by
          apply (normQ_eq_iff _ _ _ _ _ _).2
          have e : (x.num * Int.ofNat 1 + -N * Int.ofNat x.den) * Int.ofNat (1 * (r.den * r.den))
              = (x.num - N * Int.ofNat x.den) * (Int.ofNat r.den * Int.ofNat r.den) :=
            sub_den N x.num (Int.ofNat x.den) r.den
          rw [e, h2]; lib_int
      _ = ratR.mul (cqL ps s2 b2) (normQ (r.num * r.num) (r.den * r.den) (mul_pos' r.den_pos r.den_pos)) :=
          (rmul (clsL s2 ps b2) (r.num * r.num) 1 (r.den * r.den) (Nat.succ_pos 0) (mul_pos' r.den_pos r.den_pos)).symm
      _ = ratR.mul (cqL ps s2 b2) (ratR.mul r r) := congrArg (ratR.mul (cqL ps s2 b2)) (e_yy r).symm

end PtCertZ

#print axioms PtCertZ.onE_of_intZ
#print axioms PtCertZ.nd_ofZ
#print axioms PtCertZ.hc_of_intZ

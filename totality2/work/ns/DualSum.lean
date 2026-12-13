/-
  ns/DualSum.lean — T37 goal NS-CN1c-9b (dual coordinates): for basis fields E_q (q < n) and coefficients c, the
  field s(c) = sum_q c_q E_q, and any field m, the dual coordinates P'_q = sum over the box of vdot (m k) (E_q k)
  satisfy
    sum_q c_q P'_q = sum over the box of vdot (m k) (s(c) k),
  the linear identity that turns the acute condition of ns/GalerkinQ fields into one on the coordinates c.
    sfield              s(c) = sum_{q < n} c_q E_q
    dual                P'_q
    vdot_add, vdot_sc, vdot_vz     vdot is linear in its second argument
    lsum_sc             sum of q f = q sum f
    dual_sum            the statement
  Lean 4 core plus ns/LsumPerm. Proofs by hand.
-/
import ns.LsumPerm

namespace DualSum
open LibRat LibRing GalerkinQ FlatV AcuteSum LsumPerm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The field s(c) = sum_{q < n} c_q E_q. -/
def sfield (E : Nat → K3 → V) (c : Nat → Q) : Nat → K3 → V
  | 0 => fun _ => vz
  | n + 1 => fun k => vadd (sfield E c n k) (vsc (c n) (E n k))

/-- The dual coordinate P'_q of m on the box l. -/
def dual (l : List K3) (m : K3 → V) (E : Nat → K3 → V) (q : Nat) : Q :=
  lsumK (fun k => vdot (m k) (E q k)) l

theorem vdot_add (a b c : V) : vdot a (vadd b c) = A (vdot a b) (vdot a c) := by
  show A (A (A (A (A (M a.x.re (A b.x.re c.x.re)) (M a.x.im (A b.x.im c.x.im))) (M a.y.re (A b.y.re c.y.re)))
      (M a.y.im (A b.y.im c.y.im))) (M a.z.re (A b.z.re c.z.re))) (M a.z.im (A b.z.im c.z.im))
    = A (A (A (A (A (A (M a.x.re b.x.re) (M a.x.im b.x.im)) (M a.y.re b.y.re)) (M a.y.im b.y.im))
      (M a.z.re b.z.re)) (M a.z.im b.z.im))
      (A (A (A (A (A (M a.x.re c.x.re) (M a.x.im c.x.im)) (M a.y.re c.y.re)) (M a.y.im c.y.im))
      (M a.z.re c.z.re)) (M a.z.im c.z.im))
  lib_ring

theorem vdot_sc (q : Q) (a b : V) : vdot a (vsc q b) = M q (vdot a b) := by
  show A (A (A (A (A (M a.x.re (M q b.x.re)) (M a.x.im (M q b.x.im))) (M a.y.re (M q b.y.re)))
      (M a.y.im (M q b.y.im))) (M a.z.re (M q b.z.re))) (M a.z.im (M q b.z.im))
    = M q (A (A (A (A (A (M a.x.re b.x.re) (M a.x.im b.x.im)) (M a.y.re b.y.re)) (M a.y.im b.y.im))
      (M a.z.re b.z.re)) (M a.z.im b.z.im))
  lib_ring

theorem vdot_vz (a : V) : vdot a vz = ratR.zero := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.zero)) (M a.y.re ratR.zero)) (M a.y.im ratR.zero))
      (M a.z.re ratR.zero)) (M a.z.im ratR.zero) = ratR.zero
  lib_ring

theorem lsum_sc (q : Q) (f : K3 → Q) : ∀ l : List K3, lsumK (fun k => M q (f k)) l = M q (lsumK f l)
  | [] => by
    show ratR.zero = M q ratR.zero
    lib_ring
  | k :: l => by
    show A (M q (f k)) (lsumK (fun k => M q (f k)) l) = M q (A (f k) (lsumK f l))
    rw [lsum_sc q f l]
    lib_ring

/-- **sum_q c_q P'_q = sum over the box of vdot (m k) (s(c) k).** -/
theorem dual_sum (l : List K3) (m : K3 → V) (E : Nat → K3 → V) (c : Nat → Q) : ∀ n : Nat,
    sumQ (fun q => M (c q) (dual l m E q)) n = lsumK (fun k => vdot (m k) (sfield E c n k)) l
  | 0 => by
    show ratR.zero = lsumK (fun k => vdot (m k) vz) l
    rw [lsum_congr _ _ (fun k => vdot_vz (m k)) l, lsum_zero l]
  | n + 1 => by
    show A (sumQ (fun q => M (c q) (dual l m E q)) n) (M (c n) (dual l m E n))
      = lsumK (fun k => vdot (m k) (vadd (sfield E c n k) (vsc (c n) (E n k)))) l
    rw [dual_sum l m E c n,
      lsum_congr _ (fun k => A (vdot (m k) (sfield E c n k)) (M (c n) (vdot (m k) (E n k))))
        (fun k => (vdot_add (m k) _ _).trans (congrArg (A (vdot (m k) (sfield E c n k))) (vdot_sc (c n) (m k) (E n k)))) l,
      lsum_add, lsum_sc]
    all_goals rfl

end DualSum

#print axioms DualSum.sfield
#print axioms DualSum.dual
#print axioms DualSum.vdot_add
#print axioms DualSum.vdot_sc
#print axioms DualSum.vdot_vz
#print axioms DualSum.lsum_sc
#print axioms DualSum.dual_sum

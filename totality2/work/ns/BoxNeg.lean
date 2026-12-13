/-
  ns/BoxNeg.lean — T37 goal NS-CN1c-9e4j (reindexing the box under k ↦ −k, the first step of the global Bessel
  inequality on the half box): for every F,
      Σ_{k ∈ box R} F(−k) = Σ_{k ∈ box R} F(k).
  Proof from the delta property ns/BoxDelta.box_hd: F(−k) = Σ_r [r = −k] F(r), swap the double sum
  (ns/LsumPerm.lsum_swap), rewrite [r = −k] as [k = −r], and collapse again; inBox R (−x) = inBox R x (TriZero.nbox).
    ite_idem     [c] [c] x = [c] x
    ind_box      Σ_box [inBox k] G(k) = Σ_box G
    iff_neg      r = −k ↔ k = −r
    box_neg      the statement
  Lean 4 core plus ns/BoxDelta. Proofs by hand.
-/
import ns.BoxDelta

namespace BoxNeg
open LibRat LibRing LibInt GalerkinQ FlatV TriZero BoxDelta LsumPerm

theorem ite_idem (c : Bool) (x : Q) :
    (if c = true then (if c = true then x else ratR.zero) else ratR.zero) = (if c = true then x else ratR.zero) := by
  cases c with
  | true => rfl
  | false => rfl

theorem ind_box (R : Nat) (G : K3 → Q) :
    lsumK (fun k => if inBox R k = true then G k else ratR.zero) (box R) = lsumK G (box R) := by
  rw [lsumK_eq, lsumK_eq]
  unfold box
  rw [lsumG_filter, lsumG_filter]
  exact lsumG_congr _ _ (fun a => ite_idem (inBox R a) (G a)) _

theorem iff_neg (r k : K3) : r = kneg k ↔ k = kneg r := by
  constructor
  · intro h
    rw [h]
    apply k_ext
    · show k.1 = -(-k.1); lib_int
    · show k.2.1 = -(-k.2.1); lib_int
    · show k.2.2 = -(-k.2.2); lib_int
  · intro h
    rw [h]
    apply k_ext
    · show r.1 = -(-r.1); lib_int
    · show r.2.1 = -(-r.2.1); lib_int
    · show r.2.2 = -(-r.2.2); lib_int

/-- **Box sums are invariant under k ↦ −k.** -/
theorem box_neg (R : Nat) (F : K3 → Q) : lsumK (fun k => F (kneg k)) (box R) = lsumK F (box R) := by
  have hD := box_hd R
  calc lsumK (fun k => F (kneg k)) (box R)
      = lsumK (fun k => if inBox R k = true then F (kneg k) else ratR.zero) (box R) := (ind_box R _).symm
    _ = lsumK (fun k => lsumK (fun r => dl r (kneg k) (F r)) (box R)) (box R) := by
        apply lsum_congr
        intro k
        exact ((hD (kneg k) F).trans (by rw [nbox])).symm
    _ = lsumK (fun r => lsumK (fun k => dl r (kneg k) (F r)) (box R)) (box R) := lsum_swap _ _ _
    _ = lsumK (fun r => lsumK (fun k => dl k (kneg r) (F r)) (box R)) (box R) := by
        apply lsum_congr
        intro r
        apply lsum_congr
        intro k
        exact dl_iff _ _ _ _ _ (iff_neg r k)
    _ = lsumK (fun r => if inBox R r = true then F r else ratR.zero) (box R) := by
        apply lsum_congr
        intro r
        exact (hD (kneg r) (fun _ => F r)).trans (by rw [nbox])
    _ = lsumK F (box R) := ind_box R F

end BoxNeg

#print axioms BoxNeg.ite_idem
#print axioms BoxNeg.ind_box
#print axioms BoxNeg.iff_neg
#print axioms BoxNeg.box_neg

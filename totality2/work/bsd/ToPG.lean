/-
  bsd/ToPG.lean — BSD goal T39F-E1e-3e (projective points to window 1's points, generic part): over a commutative
  ring K with field data F (lang/ChordGroup.FD), the map
      toP [X : Y : Z] = O if Z = 0,   (X/Z, Y/Z) otherwise
  depends only on the projective point: two nonzero triples with vanishing 2x2 minors (X Y' = X' Y, X Z' = X' Z,
  Y Z' = Y' Z) have the same image (toP_prop). The field data makes K a field, so no domain hypothesis is needed.
    toP         the map
    zero_of_mul a b = 0 with a invertible gives b = 0
    frac_eq     a d = b c with e c = 1, f d = 1 gives a e = b f
    toP_prop    the statement
  Lean 4 core plus lang/ChordGroup (window 1, via lib_shared). Proofs by hand (lib_ring).
-/
import lang.ChordGroup

namespace ToPG

open DetChain LibRing ChordGroup

section
variable {R : Type} (K : CRing R)

/-- **[X : Y : Z] to a point: O when Z = 0, (X/Z, Y/Z) otherwise.** -/
def toP (F : FD K) (X Y Z : R) : Pt R :=
  match F.isz Z with
  | true => Pt.O
  | false => Pt.A (K.mul X (F.inv Z)) (K.mul Y (F.inv Z))

theorem zero_of_mul (F : FD K) (a b : R) (ha : F.isz a = false) (h : K.mul a b = K.zero) : b = K.zero := by
  have k : b = K.add (K.mul (F.inv a) (K.mul a b)) (K.mul b (K.add K.one (K.neg (K.mul (F.inv a) a)))) := by
    lib_ring
  rw [k, h, F.hi a ha]
  lib_ring

theorem frac_eq (a b c d e f : R) (he : K.mul e c = K.one) (hf : K.mul f d = K.one)
    (h : K.mul a d = K.mul b c) : K.mul a e = K.mul b f := by
  have k : K.mul a e = K.add (K.add (K.add (K.mul b f) (K.mul (K.add (K.mul a d) (K.neg (K.mul b c))) (K.mul e f)))
      (K.mul (K.mul a e) (K.add K.one (K.neg (K.mul f d))))) (K.mul (K.mul b f) (K.add (K.mul e c) (K.neg K.one))) := by
    lib_ring
  rw [k, h, hf, he]
  lib_ring

/-- Z = 0 with Z' invertible and X Z' = X' Z forces X = 0. -/
theorem zero_side (F : FD K) (X X' Z Z' : R) (hz : Z = K.zero) (hz' : F.isz Z' = false)
    (c : K.mul X Z' = K.mul X' Z) : X = K.zero := by
  apply zero_of_mul K F Z' X hz'
  have k : K.mul Z' X = K.mul X Z' := by lib_ring
  rw [k, c, hz]
  lib_ring

/-- **Proportional nonzero triples give the same point.** -/
theorem toP_prop (F : FD K) (X Y Z X' Y' Z' : R) (hv : X = K.zero → Y = K.zero → Z = K.zero → False)
    (hv' : X' = K.zero → Y' = K.zero → Z' = K.zero → False)
    (c2 : K.mul X Z' = K.mul X' Z) (c3 : K.mul Y Z' = K.mul Y' Z) :
    toP K F X Y Z = toP K F X' Y' Z' := by
  unfold toP
  cases hz : F.isz Z with
  | true =>
    cases hz' : F.isz Z' with
    | true => rfl
    | false =>
      have z0 := F.hz Z hz
      exact (hv (zero_side K F X X' Z Z' z0 hz' c2) (zero_side K F Y Y' Z Z' z0 hz' c3) z0).elim
  | false =>
    cases hz' : F.isz Z' with
    | true =>
      have z0 := F.hz Z' hz'
      exact (hv' (zero_side K F X' X Z' Z z0 hz c2.symm) (zero_side K F Y' Y Z' Z z0 hz c3.symm) z0).elim
    | false =>
      have hx := frac_eq K X X' Z Z' (F.inv Z) (F.inv Z') (F.hi Z hz) (F.hi Z' hz') c2
      have hy := frac_eq K Y Y' Z Z' (F.inv Z) (F.inv Z') (F.hi Z hz) (F.hi Z' hz') c3
      exact (congrArg (fun u => (Pt.A u (K.mul Y (F.inv Z)) : Pt R)) hx).trans
        (congrArg (fun v => (Pt.A (K.mul X' (F.inv Z')) v : Pt R)) hy)

end

end ToPG

#print axioms ToPG.toP
#print axioms ToPG.zero_of_mul
#print axioms ToPG.frac_eq
#print axioms ToPG.zero_side
#print axioms ToPG.toP_prop

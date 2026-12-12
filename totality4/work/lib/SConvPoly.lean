/-
  lib/SConvPoly.lean — T46 shared library: polynomials and finite sums/products of convergent sequences
  in an ordered field (SeqCont.SConv in kSp), 1 ≠ 0.
    horner cs x             c₀ + x(c₁ + x(c₂ + …)) for a coefficient list cs
    sconv_horner            x_n → L ⇒ p(x_n) → p(L)
    fsum, fprod             Σ_{k<m} a_k, Π_{k<m} a_k
    sconv_fsum, sconv_fprod finite sums and products of convergent sequences converge to the sum / product of limits
    sconv_pow               x_n → L ⇒ x_n^k → L^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvField

namespace LibSConvPoly
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvField

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def horner : List R → R → R
  | [], _ => K.zero
  | c :: cs, x => K.add c (K.mul x (horner cs x))

include F h10 in
/-- **Polynomials preserve limits.** -/
theorem sconv_horner {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) :
    ∀ cs : List R, SConv K P (kSp K P) (fun n => horner K cs (x n)) (horner K cs L)
  | [] => sconv_const K P (kSp K P) K.zero
  | c :: cs => sconv_add K P F (sconv_const K P (kSp K P) c) (sconv_mul K P F h10 hx (sconv_horner hx cs))

def fsum (a : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (fsum a m) (a m)

def fprod (a : Nat → R) : Nat → R
  | 0 => K.one
  | m + 1 => K.mul (fprod a m) (a m)

include F in
theorem sconv_fsum (x : Nat → Nat → R) (L : Nat → R) (hx : ∀ k, SConv K P (kSp K P) (fun n => x k n) (L k)) :
    ∀ m, SConv K P (kSp K P) (fun n => fsum K (fun k => x k n) m) (fsum K L m)
  | 0 => sconv_const K P (kSp K P) K.zero
  | m + 1 => sconv_add K P F (sconv_fsum x L hx m) (hx m)

include F h10 in
theorem sconv_fprod (x : Nat → Nat → R) (L : Nat → R) (hx : ∀ k, SConv K P (kSp K P) (fun n => x k n) (L k)) :
    ∀ m, SConv K P (kSp K P) (fun n => fprod K (fun k => x k n) m) (fprod K L m)
  | 0 => sconv_const K P (kSp K P) K.one
  | m + 1 => sconv_mul K P F h10 (sconv_fprod x L hx m) (hx m)

include F h10 in
theorem sconv_pow {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) (k : Nat) :
    SConv K P (kSp K P) (fun n => fprod K (fun _ => x n) k) (fprod K (fun _ => L) k) :=
  sconv_fprod K P F h10 (fun _ n => x n) (fun _ => L) (fun _ => hx) k

end LibSConvPoly

#print axioms LibSConvPoly.sconv_horner
#print axioms LibSConvPoly.sconv_fsum
#print axioms LibSConvPoly.sconv_fprod
#print axioms LibSConvPoly.sconv_pow

/-
  ym/GqPoly — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7c): the polynomial weight of ym/PolySg is a polynomial
  of bounded degree in every link, in the sense of ym/LinkInv.
    one_sub   1 − F is of the degree of F
    pw_pn     F^k is of degree dk D k = k D (written by recursion)
    df_pn     the plaquette energy E is of degree 4
    gq_pn     **g = q(1 − ρ E) is of degree dk (dk 4 M) M' = 4 M M' in every link**
  So the sums over the configurations which are invariant for the polynomials of this degree are invariant for the functions which contain
  g, unlike the indicator of ym/SliceCut.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PolySg
import ym.SliceTK

namespace GqPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum GaussSum CellLoss FlatStep GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss JointPoly GaugeAct
open SU2Char (cN)
open SliceTK (jq_pn)
open PolySg (uq gq)

/-- k D -/
def dk (D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => D + dk D k

section
variable (n : Nat)

theorem one_sub (D : Nat) (F : Cf ratR n → Q) (h : PN D n F) : PN D n (fun x => ratR.add ratR.one (ratR.neg (F x))) :=
  pn_cg D n (fun x => ratR.add ratR.one (ratR.mul (ratR.neg ratR.one) (F x))) _ (fun x => by
    show ratR.add ratR.one (ratR.neg (F x)) = ratR.add ratR.one (ratR.mul (ratR.neg ratR.one) (F x))
    generalize F x = r
    lib_ring) (pn_ad D n _ _ (pn_c D ratR.one n) (pn_sc D n (ratR.neg ratR.one) F h))

theorem pw_pn (D : Nat) (F : Cf ratR n → Q) (h : PN D n F) : ∀ k, PN (dk D k) n (fun x => PolyCut.pw ratR (F x) k)
  | 0 => pn_c 0 ratR.one n
  | k + 1 => pn_mu D (dk D k) n F _ h (pw_pn D F h k)

variable (P : List (Nat × Nat × Nat × Nat))

theorem up_pn : PN 4 n (fun y => sm ratR (pl ratR (vl ratR n y)) P) := by
  have c := jq_vl n
  exact pn_su 4 n P (fun y p => pl ratR (vl ratR n y) p) (fun p => jq_pn n 4 _ (jq_mu 3 1 n _ _ (jq_mu 2 1 n _ _ (jq_mu 1 1 n _ _ (c p.1) (c p.2.1)) (jq_qc 1 n _ (c p.2.2.1))) (jq_qc 1 n _ (c p.2.2.2))) 0)

/-- the plaquette energy -/
theorem df_pn : PN 4 n (SliceCut.df n P) :=
  pn_cg 4 n (fun z => ratR.add (cN ratR P.length) (ratR.mul (ratR.neg ratR.one) (sm ratR (pl ratR (vl ratR n z)) P))) _ (fun z => by
    show ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR (vl ratR n z)) P)) = _
    generalize sm ratR (pl ratR (vl ratR n z)) P = r
    generalize cN ratR P.length = c
    lib_ring) (pn_ad 4 n _ _ (pn_c 4 (cN ratR P.length) n) (pn_sc 4 n (ratR.neg ratR.one) _ (up_pn n P)))

variable (ρ : Q)

theorem uq_pn : PN 4 n (uq n P ρ) := one_sub n 4 _ (pn_sc 4 n ρ _ (df_pn n P))

/-- **the polynomial weight of the small fields is a polynomial in every link** -/
theorem gq_pn (M M' : Nat) : PN (dk (dk 4 M) M') n (gq n P ρ M M') :=
  one_sub n _ _ (pw_pn n _ _ (one_sub n _ _ (pw_pn n 4 _ (uq_pn n P ρ) M)) M')
end

end GqPoly

#print axioms GqPoly.pw_pn
#print axioms GqPoly.df_pn
#print axioms GqPoly.gq_pn

/-
  ym/ChessIns — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14c): the chessboard inequality for an insertion at one time.
  V is a symmetric kernel without negative values, E a kernel whose value depends on the first configuration only, E(x, y) = d(x) with d ≥ 0.
    nn_cmp   the composition of kernels without negative values has none
    v0       **the trace of every word of such kernels is not negative**, the hypothesis left open in ym/ChessKer
    ins_v    the slab V d V, two steps of time with d in the middle, is a symmetric kernel ∫ V(x, z) d(z) V(z, y) dz
    pow_d    d^m is again such an insertion
    chess    **for n = 2^k slabs of two steps: tr(V d^m V · V^(2n−2))^n tr(V^(2n)) ≤ tr((V d^m V)^n) tr(V^(2n))^n**, for every m
  With d the defect of a plaquette in a slice of space this is the first step from the moments of one plaquette to those of the action.  Only the slices at every second time are filled,
  and only the direction of time is used here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessKer

namespace ChessIns

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open OpPow (evm)
open ChessWord (F rm p2)
open ChessKer (kw val)
open YMChain (Pos)
open LinkIntegral (pwR)

section
variable (S : Nat)

/-- no negative values -/
def Nn (A : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → ratO.le ratR.zero (evC SU2.N A (cat [x, y]))

theorem nn_cmp (A B : MP) (hA : Nn S A) (hB : Nn S B) : Nn S (cmp S A B) := fun x y hx hy ux uy => by
  have e := WedgeLoss.fi_int S A B x y
  have p : ratO.le ratR.zero (integN SU2 haarSU2 S (WedgeLoss.Fi S A B x y)) := int_pos S _ (fun z hz uz => by
    have v : evC SU2.N (WedgeLoss.Fi S A B x y) z = ratR.mul (evC SU2.N A (cat [x, z])) (evC SU2.N B (cat [z, y])) := WedgeLoss.fi_val S A B x y z hx hy hz
    rw [v]
    exact ratO.mul_nonneg _ _ (hA x z hx hz ux uz) (hB z y hz hy uz uy))
  rw [e] at p
  exact p

theorem tr_nn (A : MP) (hA : Nn S A) : ratO.le ratR.zero (tr S A) := int_pos S _ (fun x hx ux => by
  rw [pk1 S A x hx]
  exact hA x x hx hx ux ux)

theorem kw_nn (K : Bool → MP) (h : ∀ a, Nn S (K a)) : ∀ (u : List Bool) (a : Bool), Nn S (kw S K a u)
  | [], a => h a
  | b :: u, a => nn_cmp S _ _ (h a) (kw_nn K h u b)

/-- **the traces of the words** -/
theorem v0 (K : Bool → MP) (h : ∀ a, Nn S (K a)) (w : List Bool) : ratO.le ratR.zero (val S K w) := by
  cases w with
  | nil => exact LimLe.one_pos.1
  | cons a u => exact tr_nn S _ (kw_nn S K h u a)

/-- a function of the first configuration -/
def Dg (E : MP) (d : Cf → Q) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → evC SU2.N E (cat [x, y]) = d x

/-- the slab with the insertion -/
def ins (V E : MP) : MP := cmp S V (mpMul E V)

variable (V : MP) (hV : Sy S V) (nV : Nn S V) (E : MP) (d : Cf → Q) (hE : Dg S E d) (d0 : ∀ x : Cf, x.length = S → UC x → ratO.le ratR.zero (d x))

include hE in
/-- the integrand -/
theorem ins_v (z x y : Cf) (hz : z.length = S) (hx : x.length = S) (hy : y.length = S) (uz : UC z) (uy : UC y) :
    evC SU2.N (mpMul (pk S 3 1 0 V) (pk S 3 0 2 (mpMul E V))) (z ++ cat [x, y]) = ratR.mul (evC SU2.N V (cat [x, z])) (ratR.mul (d z) (evC SU2.N V (cat [z, y]))) := by
  rw [cmp_in S V (mpMul E V) z x y hz hx hy, evm, hE z y hz hy uz uy]

include hV hE in
theorem ins_sy : Sy S (ins S V E) := fun x y hx hy ux uy => iL_ext S _ _ _ _ (fun z hz uz => by
  rw [ins_v S V E d hE z x y hz hx hy uz uy, ins_v S V E d hE z y x hz hy hx uz ux, hV x z hx hz ux uz, hV z y hz hy uz uy]
  generalize evC SU2.N V (cat [z, x]) = a
  generalize evC SU2.N V (cat [y, z]) = b
  generalize d z = c
  lib_ring)

include nV hE d0 in
theorem ins_nn : Nn S (ins S V E) := nn_cmp S _ _ nV (fun x y hx hy ux uy => by
  rw [evm, hE x y hx hy ux uy]
  exact ratO.mul_nonneg _ _ (d0 x hx ux) (nV x y hx hy ux uy))

/-- E^(m+1) -/
def pE (E : MP) : Nat → MP
  | 0 => E
  | m + 1 => mpMul E (pE E m)
/-- d^(m+1) -/
def pd (d : Cf → Q) : Nat → Cf → Q
  | 0 => d
  | m + 1 => fun x => ratR.mul (d x) (pd d m x)

include hE in
theorem pow_d : ∀ m, Dg S (pE E m) (pd d m)
  | 0 => hE
  | m + 1 => fun x y hx hy ux uy => by
    show evC SU2.N (mpMul E (pE E m)) (cat [x, y]) = ratR.mul (d x) (pd d m x)
    rw [evm, hE x y hx hy ux uy, pow_d m x y hx hy ux uy]

include d0 in
theorem pd_nn : ∀ (m : Nat) (x : Cf), x.length = S → UC x → ratO.le ratR.zero (pd d m x)
  | 0, x, hx, ux => d0 x hx ux
  | m + 1, x, hx, ux => ratO.mul_nonneg _ _ (d0 x hx ux) (pd_nn m x hx ux)

/-- the two slabs -/
def Ks (m : Nat) : Bool → MP
  | true => ins S V (pE E m)
  | false => cmp S V V

include hV nV hE d0 in
/-- **the chessboard inequality for the powers of an insertion** -/
theorem chess (m k : Nat) (z0 : Pos ratR ratO (F (val S (Ks S V E m)) 0 (p2 k))) :
    ratO.le (ratR.mul (ChessWord.sq (F (val S (Ks S V E m)) 1 (rm 0 k)) k) (F (val S (Ks S V E m)) 0 (p2 k)))
      (ratR.mul (F (val S (Ks S V E m)) (p2 k) 0) (ChessWord.sq (F (val S (Ks S V E m)) 0 (p2 k)) k)) := by
  have sy : ∀ a, Sy S (Ks S V E m a) := fun a => by
    cases a with
    | true => exact ins_sy S V hV (pE E m) (pd d m) (pow_d S E d hE m)
    | false => exact fun x y hx hy ux uy => cmp_tr S V V hV hV x y hx hy ux uy
  have nn : ∀ a, Nn S (Ks S V E m a) := fun a => by
    cases a with
    | true => exact ins_nn S V nV (pE E m) (pd d m) (pow_d S E d hE m) (pd_nn S d d0 m)
    | false => exact nn_cmp S V V nV nV
  exact ChessKer.chess S (Ks S V E m) sy (v0 S _ nn) k z0
end

end ChessIns
#print axioms ChessIns.nn_cmp
#print axioms ChessIns.tr_nn
#print axioms ChessIns.kw_nn
#print axioms ChessIns.v0
#print axioms ChessIns.ins_v
#print axioms ChessIns.ins_sy
#print axioms ChessIns.ins_nn
#print axioms ChessIns.pow_d
#print axioms ChessIns.pd_nn
#print axioms ChessIns.chess

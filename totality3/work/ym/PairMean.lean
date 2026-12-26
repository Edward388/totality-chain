/-
  ym/PairMean — T45, CL1-b3 step 4b, route (4): the change of the loss is the loss times an excess of the pair state.
  K is a kernel on a time slice with nonnegative diagonal and two by two minors, z = tr K, Z = ∬ K(x,y)² the trace at twice the time,
  G = z² − Z the loss (ym/GramCorr), w a function of one slice, a = ∫ w(x) K(x,x), T = ∬ w(x) K(x,y)².
    Pw         ∬ w(x) (K(x,x) K(y,y) − K(x,y)²): the insertion of w in the pair state, whose weight is nonnegative with total mass G
    pair_eq    **Pw = a z − T**
    pair_id    **(a z) Z − z² T = Pw Z − G T**: the difference of the means a / z and T / Z, times z² Z, is G Z times the difference of the
               mean of w in the pair state, Pw / G, and its mean T / Z at twice the time
    pair_iff   so an excess of at most E of the pair state is the same as (a z) Z ≤ z² T + E G Z
    pair_const, pair_lin   a constant has no excess, and Pw is linear in w: the excess of a sum over the slice is the sum of the excesses
    pair_bd    |Pw| ≤ c G for |w| ≤ c;  pair_kp: the hypothesis holds for the kernels of 2(n+1) steps
  With w the action of a slice the volume appears in the excess only: what is needed is that the pair state differs from the state of
  lowest energy by a bounded amount of action, not by an amount for each site.  That bound is not proved here.
  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.GramCorr

namespace PairMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab)
open GramCorr (Gr Dg Pd Zz Gp av Tc wt pv int_two2 split_int gap_eq dg_nn two_bd int_l)

section
variable (S : Nat) (K : MP)

/-- **the insertion of w in the pair state** -/
def Pw (w : MP) : Q := integN SU2 haarSU2 (S + S) (mpMul (pk S 2 0 0 w) (Dg S K))

/-- **as a difference of the insertions at one and at twice the time** -/
theorem pair_eq (w : MP) : Pw S K w = ratR.add (ratR.mul (av S K w) (tr S K)) (ratR.neg (Tc S K w)) := by
  unfold Pw
  rw [split_int]
  have e : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 0 0 w) (Pd S K)) = ratR.mul (av S K w) (tr S K) := by
    unfold av
    rw [ratR.mul_comm, ← int_two2 S (mpMul w K) K]
    refine int_eq _ _ _ (fun c' hc uc => ?_)
    obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c' hc uc
    have ec : c' = cat [x, y] := by
      show c' = x ++ (y ++ [])
      rw [apnil]
      exact e
    unfold Pd
    rw [evC_mul SU2, evC_mul SU2, evC_mul SU2, ec, (pv S w x y hx hy).1, (pv S K x y hx hy).1, (pv S K x y hx hy).2, (pv S (mpMul w K) x y hx hy).1, evC_mul SU2]
    generalize evC SU2.N w (cat [x, x]) = a1
    generalize evC SU2.N K (cat [x, x]) = a3
    generalize evC SU2.N K (cat [y, y]) = a4
    show ratR.mul a1 (ratR.mul a4 a3) = ratR.mul a4 (ratR.mul a1 a3)
    lib_ring
  rw [e]
  rfl

/-- **the difference of the means is the loss times the excess** -/
theorem pair_id (w : MP) : ratR.add (ratR.mul (ratR.mul (av S K w) (tr S K)) (Zz S K)) (ratR.neg (ratR.mul (ratR.mul (tr S K) (tr S K)) (Tc S K w))) =
    ratR.add (ratR.mul (Pw S K w) (Zz S K)) (ratR.neg (ratR.mul (Gp S K) (Tc S K w))) := by
  rw [pair_eq]
  unfold Gp
  generalize av S K w = a
  generalize tr S K = z
  generalize Zz S K = y
  generalize Tc S K w = t
  lib_ring

/-- the excess of w in the pair state is at most E -/
def Ex (w : MP) (E : Q) : Prop :=
  ratO.le (ratR.mul (Pw S K w) (Zz S K)) (ratR.add (ratR.mul (Gp S K) (Tc S K w)) (ratR.mul E (ratR.mul (Gp S K) (Zz S K))))

/-- **the excess is the change of the mean** -/
theorem pair_iff (w : MP) (E : Q) : Ex S K w E ↔ ratO.le (ratR.mul (ratR.mul (av S K w) (tr S K)) (Zz S K))
    (ratR.add (ratR.mul (ratR.mul (tr S K) (tr S K)) (Tc S K w)) (ratR.mul E (ratR.mul (Gp S K) (Zz S K)))) := by
  have i := pair_id S K w
  unfold Ex
  generalize ratR.mul (ratR.mul (av S K w) (tr S K)) (Zz S K) = p at *
  generalize ratR.mul (ratR.mul (tr S K) (tr S K)) (Tc S K w) = q at *
  generalize ratR.mul (Pw S K w) (Zz S K) = r at *
  generalize ratR.mul (Gp S K) (Tc S K w) = s at *
  generalize ratR.mul E (ratR.mul (Gp S K) (Zz S K)) = e
  constructor
  · intro h
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
    refine Eq.trans (b := ratR.add e (ratR.neg (ratR.add p (ratR.neg q)))) (by lib_ring) ?_
    rw [i]
    show _ = ratR.add (ratR.add s e) (ratR.neg r)
    lib_ring
  · intro h
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
    refine Eq.trans (b := ratR.add e (ratR.neg (ratR.add r (ratR.neg s)))) (by lib_ring) ?_
    rw [← i]
    show _ = ratR.add (ratR.add q e) (ratR.neg p)
    lib_ring

/-- the insertion is linear -/
theorem pair_lin (a b : Q) (v w : MP) : integN SU2 haarSU2 (S + S) (mpMul (lin a b (pk S 2 0 0 v) (pk S 2 0 0 w)) (Dg S K)) =
    ratR.add (ratR.mul a (Pw S K v)) (ratR.mul b (Pw S K w)) := by
  unfold Pw
  rw [← int_l]
  refine int_eq _ _ _ (fun c _ _ => ?_)
  rw [evC_mul SU2, ev_lin, ev_lin, evC_mul SU2, evC_mul SU2]
  generalize evC SU2.N (pk S 2 0 0 v) c = x
  generalize evC SU2.N (pk S 2 0 0 w) c = y
  generalize evC SU2.N (Dg S K) c = d
  show ratR.mul (ratR.add (ratR.mul a x) (ratR.mul b y)) d = ratR.add (ratR.mul a (ratR.mul x d)) (ratR.mul b (ratR.mul y d))
  lib_ring

/-- **a constant has no excess** -/
theorem pair_const (t : Q) (w : MP) (h : ∀ x : Cf, x.length = S → UC x → evC SU2.N w (cat [x, x]) = t) : Pw S K w = ratR.mul t (Gp S K) := by
  unfold Pw
  rw [← gap_eq]
  refine Eq.trans (int_eq _ _ _ (fun c' hc uc => ?_)) (HaarGenE.integN_smul SU2 haarSU2 (S + S) t (Dg S K))
  obtain ⟨x, y, e, hx, hy, ux, _⟩ := split S S c' hc uc
  have ec : c' = cat [x, y] := by
    show c' = x ++ (y ++ [])
    rw [apnil]
    exact e
  have k : evC SU2.N (pk S 2 0 0 w) c' = t := by
    rw [ec, (pv S w x y hx hy).1, h x hx ux]
  have m : evC SU2.N (mpC t) c' = t := evP_C _ t
  rw [evC_mul SU2, evC_mul SU2, k, m]

variable (h : Gr S K)
include h

/-- **the bound by the loss** -/
theorem pair_bd (w : MP) (c : Q) (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c) : ab ratR ratO (Pw S K w) (ratR.mul c (Gp S K)) := by
  have q := wt (S + S) (pk S 2 0 0 w) (Dg S K) c (fun c' hc uc => (two_bd S w c hw c' hc uc).2) (dg_nn S K h)
  rw [gap_eq] at q
  exact q

end

/-- the kernels of 2(n+1) steps -/
theorem pair_kp (S : Nat) (V : MP) (hV : Sy S V) (n : Nat) (w : MP) (c : Q) (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c) :
    ab ratR ratO (Pw S (kp S V (n + n + 1)) w) (ratR.mul c (Gp S (kp S V (n + n + 1)))) := pair_bd S _ (GramCorr.gr_kp S V hV n) w c hw

end PairMean

#print axioms PairMean.pair_eq
#print axioms PairMean.pair_id
#print axioms PairMean.pair_iff
#print axioms PairMean.pair_const
#print axioms PairMean.pair_lin
#print axioms PairMean.pair_bd
#print axioms PairMean.pair_kp

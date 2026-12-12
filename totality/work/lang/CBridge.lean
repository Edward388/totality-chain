/-
  lang/CBridge — T51 / G4 (b1) at all n, (pp2) base case: **the conic count C of lang/CMult at a prime equals the
  𝔽_p count of lang/CountP**, hence C(p) = p − χ_p(−11) for odd p ≠ 11:
    n2_mk     N2 (mk a) (mk b) = mk (a² + ab + 3b²)
    pt        [p | nf(x, y)] = δ(N2 x y, −1)              (lang/IndGlue)
    c_eq      CMult.C (p − 1) = Σ_y Σ_x δ(N2 x y, −1)     (sum over pairs, swapped)
    c_prime   CMult.C (p − 1) = p − χ_p(−11)               (lang/CountP.count)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CMult
import lang.CountP
import lang.IndGlue
import lib.IntRing
import lib.RingTac

namespace CBridge

open FTAChain DetChain YMChain FiniteRecChain ZMod CMInert QChar ConicSum

local notation "Z" => LibInt.intR

theorem n2_mk (m a b : Nat) :
    CountP.N2 m (mk (2 * m + 1 + 1) a) (mk (2 * m + 1 + 1) b) = mk (2 * m + 1 + 1) (a * a + a * b + 3 * (b * b)) := by
  show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (mk _ a) (mk _ a))
      ((ring (2 * m + 1 + 1)).mul (mk _ a) (mk _ b)))
      ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (mk _ 1) ((ring (2 * m + 1 + 1)).add (mk _ 1) (mk _ 1)))
        ((ring (2 * m + 1 + 1)).mul (mk _ b) (mk _ b))) = _
  rw [TwoPower.mk_mul, TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add, PrimeOneModQ.mk_add,
    PrimeOneModQ.mk_add, TwoPower.mk_mul, PrimeOneModQ.mk_add]
  all_goals rfl

theorem pt (m : Nat) (x y : Zp (2 * m + 1 + 1)) :
    CMult.ind (2 * m + 1 + 1) (CMult.nf x.val y.val)
      = delta Z (CountP.N2 m x y) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have hN : CountP.N2 m x y = mk (2 * m + 1 + 1) (x.val * x.val + x.val * y.val + 3 * (y.val * y.val)) := by
    have e : CountP.N2 m x y = CountP.N2 m (mk _ x.val) (mk _ y.val) := by rw [mk_val, mk_val]
    exact e.trans (n2_mk m x.val y.val)
  rw [hN]
  unfold CMult.ind delta
  by_cases h : md (2 * m + 1 + 1) (CMult.nf x.val y.val) = 0
  · have h' : md (2 * m + 1 + 1) (1 + (x.val * x.val + x.val * y.val + 3 * (y.val * y.val))) = 0 :=
      (congrArg (md (2 * m + 1 + 1)) (nadd_comm 1 _)).trans h
    rw [ite_pos' _ _ h, ite_pos' _ _ (show mk (2 * m + 1 + 1) (x.val * x.val + x.val * y.val + 3 * (y.val * y.val)) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one from (IndGlue.glue _ 1 _).1 h')]
    rfl
  · have h' : ¬ md (2 * m + 1 + 1) (1 + (x.val * x.val + x.val * y.val + 3 * (y.val * y.val))) = 0 :=
      fun e => h ((congrArg (md (2 * m + 1 + 1)) (nadd_comm _ 1)).trans e)
    rw [ite_neg' _ _ h, ite_neg' _ _ (fun (e : mk (2 * m + 1 + 1) (x.val * x.val + x.val * y.val + 3 * (y.val * y.val)) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) => h' ((IndGlue.glue _ 1 _).2 e))]
    rfl

theorem c_eq (m : Nat) : CMult.C (2 * m + 1 + 1)
    = sumK Z (fun y => sumK Z (fun x => delta Z (CountP.N2 m x y) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))
        (L m)) (L m) := by
  unfold CMult.C
  rw [ConvMult.sumK_pairs]
  rw [sumK_swap Z (fun x y => CMult.ind (2 * m + 1 + 1) (CMult.nf x.val y.val)) (allZ _ (2 * m + 1 + 1 + 1))
    (allZ _ (2 * m + 1 + 1 + 1))]
  exact sumK_ext Z _ _ (fun y => sumK_ext Z _ _ (fun x => pt m x y) _) _

theorem c_prime (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : CountP.eleven m ≠ (ring (2 * m + 1 + 1)).zero) :
    CMult.C (2 * m + 1 + 1) = ((2 * m + 1 + 1 + 1 : Nat) : Int) - chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m)) :=
  (c_eq m).trans (CountP.count m hpr h11)

end CBridge

#print axioms CBridge.n2_mk
#print axioms CBridge.pt
#print axioms CBridge.c_eq
#print axioms CBridge.c_prime

/-
  ym/TwSums — T45, CL1-b3 (Band, large boxes, step 47m-16k): **gain and cost of a mode summed over the sites of the chain**.
  A mode has two transverse polarisations.  Both pay the cost of the changing mass; only the one of ym/TwPola has the gain.  zz(δ) and zz(0) are the
  exponents of ym/TwEnds.chain for the two.
    two      3 (zz(δ) + zz(0)) = −(9 u' δ − 8 u³ t²) + er, t = h' − h
    er       er = (8 Kc u² + 6 u'²) t² + 3 (9 u'² + 3 g u'⁴) δ², the terms of second order in the numbers of the chain
    one      **u⁵ (nt − 8 (1 + s) |e|⁴) + q s · 3 (zz(δ) + zz(0)) ≤ q s er at every site**, from ym/TwTwin.site2
    sums     **the same summed over the first N sites**
    dsize    δ ≤ w' |e|²
  So the exponent of the pair of polarisations is at most minus the sum of the balances of ym/TwAng, over q s, plus the sum of er.
  Not treated: a bound of the sum of er against the main term, the errors of the complex fields (ym/TwOver, ym/TwStep), and the sum over the modes.
  Over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwTwin
import ym.TwEnds

namespace TwSums

open YMChain QBinom UVRec
open GaussLoss hiding dt
open TwLog (Hr)
open TwAng (ip sq3 nt)
open TwSite (u5 al be qr ei th)
open TwPola (xx)
open TwLead (Kc)
open TwEnds (zz)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the terms of second order of one site -/
def er (h g u δ : Nat → R) (k M : R) (n : Nat) : R :=
  K.add (K.mul (K.add (K.mul (ei K) (K.mul (Kc K k M) (K.mul (u n) (u n)))) (K.mul (K.mul (tw K) (th K)) (K.mul (u (n + 1)) (u (n + 1)))))
      (K.mul (K.add (h (n + 1)) (K.neg (h n))) (K.add (h (n + 1)) (K.neg (h n)))))
    (K.mul (K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul (u (n + 1)) (u (n + 1))))
      (K.mul (th K) (K.mul (g n) (K.mul (K.mul (u (n + 1)) (u (n + 1))) (K.mul (u (n + 1)) (u (n + 1)))))))) (K.mul (δ n) (δ n)))

/-- gain minus cost of the pair -/
def gc (h u δ : Nat → R) (n : Nat) : R := K.add (K.mul (K.mul (th K) (th K)) (K.mul (u (n + 1)) (δ n)))
  (K.neg (K.mul (ei K) (K.mul (K.mul (u n) (K.mul (u n) (u n))) (K.mul (K.add (h (n + 1)) (K.neg (h n))) (K.add (h (n + 1)) (K.neg (h n)))))))

/-- **the exponents of the two polarisations** -/
theorem two (h g u δ : Nat → R) (k M T : R) (hT : K.mul (K.add K.one (tw K)) T = K.one) (n : Nat) :
    K.mul (th K) (K.add (zz K h g u δ k M T n) (zz K h g u (fun _ => K.zero) k M T n)) = K.add (K.neg (gc K h u δ n)) (er K h g u δ k M n) := by
  unfold zz gc er TwEnds.dt
  generalize Kc K k M = c
  generalize K.add (h (n + 1)) (K.neg (h n)) = t
  generalize u (n + 1) = u'
  generalize u n = u0
  generalize g n = g0
  dsimp only
  generalize δ n = d
  have e : ∀ y : R, K.mul (th K) (K.add
      (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' d)))
        (K.add (K.mul (K.add (K.mul (K.mul (fo K) T) y) (K.mul u' u')) (K.mul t t))
          (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul u' u')) (K.mul (K.add K.one (tw K)) (K.mul g0 (K.mul (K.mul u' u') (K.mul u' u'))))) (K.mul d d))))
      (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' K.zero)))
        (K.add (K.mul (K.add (K.mul (K.mul (fo K) T) y) (K.mul u' u')) (K.mul t t))
          (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul u' u')) (K.mul (K.add K.one (tw K)) (K.mul g0 (K.mul (K.mul u' u') (K.mul u' u'))))) (K.mul K.zero K.zero))))) =
      K.add (K.mul (K.mul (K.add K.one (tw K)) T) (K.mul (ei K) (K.mul y (K.mul t t))))
        (K.add (K.neg (K.mul (K.mul (th K) (th K)) (K.mul u' d))) (K.add (K.mul (K.mul (K.mul (tw K) (th K)) (K.mul u' u')) (K.mul t t))
          (K.mul (K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul u' u')) (K.mul (th K) (K.mul g0 (K.mul (K.mul u' u') (K.mul u' u')))))) (K.mul d d)))) := fun y => by
    unfold ei th fo tw
    lib_ring
  rw [e, hT]
  generalize ei K = c8
  generalize th K = c3
  generalize tw K = c2
  lib_ring

section
variable (h g u w a1 a2 a3 e1 e2 e3 : Nat → R) (k M T ρ s κ : R)

/-- the lowering of the chain -/
def dl (n : Nat) : R := K.mul (K.mul (w n) (w (n + 1))) (xx K (a1 n) (a2 n) (a3 n) (e1 n) (e2 n) (e3 n))
/-- the balance of one site -/
def bl (n : Nat) : R := K.mul (u5 K (u n)) (K.add (nt K (e1 n) (e2 n) (e3 n) (al K (qr K ρ) s (K.mul κ (K.mul κ κ))) (be K s) (a1 n) (a2 n) (a3 n))
  (K.neg (K.mul (ei K) (K.mul (K.add K.one s) (K.mul (sq3 K (e1 n) (e2 n) (e3 n)) (sq3 K (e1 n) (e2 n) (e3 n)))))))

variable (h1 : O.le K.zero K.one) (hT : K.mul (K.add K.one (tw K)) T = K.one)
  (A1 : ∀ n, a1 (n + 1) = K.add (a1 n) (e1 n)) (A2 : ∀ n, a2 (n + 1) = K.add (a2 n) (e2 n)) (A3 : ∀ n, a3 (n + 1) = K.add (a3 n) (e3 n))
  (gh : ∀ n, K.mul (h n) (K.add K.one (g n)) = K.one) (hm : ∀ n, K.add (K.add K.one (g n)) (h n) = K.add (tw K) (sq3 K (a1 n) (a2 n) (a3 n)))
  (g0 : ∀ n, O.le K.zero (g n)) (u0 : ∀ n, O.le K.zero (u n)) (hu : ∀ n, K.mul (u n) (g n) = K.one) (hw : ∀ n, K.mul (sq3 K (a1 n) (a2 n) (a3 n)) (w n) = K.one)
  (r1 : O.le ρ K.one) (hr : ∀ n, O.le (K.mul (K.add K.one (K.neg ρ)) (g n)) (g (n + 1))) (s0 : O.le K.zero s) (k0 : O.le K.zero κ)
  (hk : ∀ n, O.le (K.mul κ (u n)) (u (n + 1)))

include h1 hT A1 A2 A3 gh hm g0 u0 hu hw r1 hr s0 k0 hk in
/-- **one site** -/
theorem one (n : Nat) : O.le (K.add (bl K u a1 a2 a3 e1 e2 e3 ρ s κ n)
      (K.mul (K.mul (qr K ρ) s) (K.mul (th K) (K.add (zz K h g u (dl K w a1 a2 a3 e1 e2 e3) k M T n) (zz K h g u (fun _ => K.zero) k M T n)))))
    (K.mul (K.mul (qr K ρ) s) (er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M n)) := by
  have m' := hm (n + 1)
  have w' := hw (n + 1)
  rw [A1, A2, A3] at m' w'
  have q := TwTwin.site2 K O h1 (g n) (g (n + 1)) (h n) (h (n + 1)) (u n) (u (n + 1)) (w n) (w (n + 1)) ρ s κ (a1 n) (a2 n) (a3 n) (e1 n) (e2 n) (e3 n)
    (gh n) (gh (n + 1)) (hm n) m' (g0 n) (g0 (n + 1)) (u0 n) (u0 (n + 1)) (hu n) (hu (n + 1)) r1 (hr n) s0 k0 (hw n) w' (hk n)
  have q' : O.le (bl K u a1 a2 a3 e1 e2 e3 ρ s κ n) (K.mul (K.mul (qr K ρ) s) (gc K h u (dl K w a1 a2 a3 e1 e2 e3) n)) := q
  rw [two K h g u _ k M T hT n]
  refine of_cert K O _ _ _ (to_sub K O _ _ q') ?_
  generalize bl K u a1 a2 a3 e1 e2 e3 ρ s κ n = x
  generalize gc K h u (dl K w a1 a2 a3 e1 e2 e3) n = y
  generalize er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M n = z
  generalize K.mul (qr K ρ) s = c
  lib_ring

include h1 hT A1 A2 A3 gh hm g0 u0 hu hw r1 hr s0 k0 hk in
/-- **the sum over the sites** -/
theorem sums : ∀ N, O.le (K.add (Hr K (bl K u a1 a2 a3 e1 e2 e3 ρ s κ) N)
      (K.mul (K.mul (qr K ρ) s) (K.mul (th K) (K.add (Hr K (zz K h g u (dl K w a1 a2 a3 e1 e2 e3) k M T) N) (Hr K (zz K h g u (fun _ => K.zero) k M T) N)))))
    (K.mul (K.mul (qr K ρ) s) (Hr K (er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M) N))
  | 0 => by
    show O.le (K.add K.zero (K.mul (K.mul (qr K ρ) s) (K.mul (th K) (K.add K.zero K.zero)))) (K.mul (K.mul (qr K ρ) s) K.zero)
    generalize K.mul (qr K ρ) s = c
    generalize th K = d
    exact R2aAbs.leq K O _ _ (by lib_ring)
  | N + 1 => by
    have p := sums N
    have q := one K O h g u w a1 a2 a3 e1 e2 e3 k M T ρ s κ h1 hT A1 A2 A3 gh hm g0 u0 hu hw r1 hr s0 k0 hk N
    show O.le (K.add (K.add (Hr K (bl K u a1 a2 a3 e1 e2 e3 ρ s κ) N) (bl K u a1 a2 a3 e1 e2 e3 ρ s κ N))
      (K.mul (K.mul (qr K ρ) s) (K.mul (th K) (K.add (K.add (Hr K (zz K h g u (dl K w a1 a2 a3 e1 e2 e3) k M T) N) (zz K h g u (dl K w a1 a2 a3 e1 e2 e3) k M T N))
        (K.add (Hr K (zz K h g u (fun _ => K.zero) k M T) N) (zz K h g u (fun _ => K.zero) k M T N))))))
      (K.mul (K.mul (qr K ρ) s) (K.add (Hr K (er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M) N) (er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M N)))
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ p) (to_sub K O _ _ q)) ?_
    generalize Hr K (bl K u a1 a2 a3 e1 e2 e3 ρ s κ) N = x1
    generalize bl K u a1 a2 a3 e1 e2 e3 ρ s κ N = x2
    generalize Hr K (zz K h g u (dl K w a1 a2 a3 e1 e2 e3) k M T) N = x3
    generalize zz K h g u (dl K w a1 a2 a3 e1 e2 e3) k M T N = x4
    generalize Hr K (zz K h g u (fun _ => K.zero) k M T) N = x5
    generalize zz K h g u (fun _ => K.zero) k M T N = x6
    generalize Hr K (er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M) N = x7
    generalize er K h g u (dl K w a1 a2 a3 e1 e2 e3) k M N = x8
    generalize K.mul (qr K ρ) s = c
    generalize th K = d
    lib_ring
end

/-- **the size of the lowering** -/
theorem dsize (a1 a2 a3 e1 e2 e3 w w' : R) (w0 : O.le K.zero w) (w0' : O.le K.zero w') (hw : K.mul (sq3 K a1 a2 a3) w = K.one) :
    O.le (K.mul (K.mul w w') (xx K a1 a2 a3 e1 e2 e3)) (K.mul w' (sq3 K e1 e2 e3)) := by
  have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 w0') (TwistGap.sq0 K O (TwPola.dt K a1 a2 a3 e1 e2 e3))
  have e : K.mul w' (sq3 K e1 e2 e3) = K.mul (K.mul (sq3 K a1 a2 a3) w) (K.mul w' (sq3 K e1 e2 e3)) := by rw [hw, K.one_mul]
  rw [e]
  refine of_cert K O _ _ _ p ?_
  unfold xx ip sq3 TwPola.dt
  lib_ring

end TwSums
#print axioms TwSums.two
#print axioms TwSums.one
#print axioms TwSums.sums
#print axioms TwSums.dsize

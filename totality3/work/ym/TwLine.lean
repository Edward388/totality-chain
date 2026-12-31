/-
  ym/TwLine — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 60): one polarisation along the whole open chain,
  from the diagonal and the links to gain and cost in the exponent.
  C_n is the determinant with the diagonal p_{n+1} ≤ G_{n+1} + h_{n+1} − l_n and squares of links b_n ≥ 1 − λ_n; 3 δ_n = l_n − λ_n + κ with a constant
  κ ≥ 0, the cost of the phases; x is the barrier with t_n − 3 δ_n, y the one with κ (ym/TwShift).
    pi_C     a chain without links has the product of its diagonal as determinant
    le_pi    C_{n+1} ≤ ρ_n C_n gives C_n ≤ Π ρ_i
    line     **C_n² E(2 Φ_n) v_0 ≤ (Π G_i)² v_n E(2 Φ_0 + Σ (z_i + second order)) E(Σ y_i)²**, z_i the gain and the cost of ym/TwEnds.zz
  With ym/TwShift.sum the last factor is at most E(r (y_0 + n κ))².  HYPOTHESES: δ ≥ 0, G + x ≥ 1, the inverses, the determinants C_n ≥ 0, and a function
  E with the rules of the exponential function.  The chain is open in time.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwFull

namespace TwLine

open YMChain QBinom UVRec GaussLoss
open TwPiv (C C_s)
open TwLog (Hr)
open TwGroup (mul2)
open TwTwo (Pi Pi_nn)
open TwPot (Ph)
open TwEnds (Pg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pi_C (f : Nat → R) : ∀ n, C K f (fun _ => K.zero) n = Pi K f n ∧ C K f (fun _ => K.zero) (n + 1) = Pi K f (n + 1)
  | 0 => ⟨rfl, by
    show f 0 = K.mul (f 0) K.one
    lib_ring⟩
  | n + 1 => ⟨(pi_C f n).2, by
    rw [C_s, (pi_C f n).2]
    show _ = K.mul (f (n + 1)) (Pi K f (n + 1))
    lib_ring⟩

theorem le_pi (h1 : O.le K.zero K.one) (c ρ : Nat → R) (c0 : c 0 = K.one) (cn : ∀ n, O.le K.zero (c n)) (r0 : ∀ n, O.le K.zero (ρ n)) (st : ∀ n, O.le (c (n + 1)) (K.mul (ρ n) (c n))) :
    ∀ n, O.le (c n) (Pi K ρ n)
  | 0 => R2aAbs.leq K O _ _ c0
  | n + 1 => O.le_trans _ _ _ (st n) (mul2 K O _ _ _ _ (r0 n) (cn n) (O.le_refl _) (le_pi h1 c ρ c0 cn r0 st n))

/-- **one polarisation along the chain** -/
theorem line (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
    (h1 : O.le K.zero K.one) (p b g h u v x y l lam δ : Nat → R) (κ k M s T : R) (g0 : ∀ n, O.le K.zero (g n)) (hM : ∀ n, O.le (g n) M) (h0 : ∀ n, O.le K.zero (h n))
    (u0 : ∀ n, O.le K.zero (u n)) (v0 : ∀ n, O.le K.zero (v n)) (gh : ∀ n, K.mul (h n) (K.add K.one (g n)) = K.one) (hu : ∀ n, K.mul (u n) (g n) = K.one)
    (hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one) (slow : ∀ n, O.le (K.mul (u (n + 1)) (u (n + 1))) (K.mul (K.add K.one (g n)) (K.mul (u n) (u n))))
    (hs : K.mul (fo K) s = K.one) (s0 : O.le K.zero s) (hk : k = K.add M (K.add K.one (tw K))) (T0 : O.le K.zero T) (hT : K.mul (K.add K.one (tw K)) T = K.one)
    (d0 : ∀ n, O.le K.zero (δ n)) (k0 : O.le K.zero κ) (hd : ∀ n, K.mul (K.add K.one (tw K)) (δ n) = K.add (K.add (l n) (K.neg (lam n))) κ)
    (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n)))))
    (hy : ∀ n, y (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (y n)) κ) (y0 : O.le K.zero (y 0)) (r1 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (x n)))
    (C0 : ∀ n, O.le K.zero (C K p b n)) (hp0 : O.le (p 0) (K.add (K.add K.one (g 0)) (K.add (x 0) (y 0))))
    (hp : ∀ n, O.le (p (n + 1)) (K.add (K.add (K.add K.one (g (n + 1))) (h (n + 1))) (K.neg (l n)))) (hb : ∀ n, O.le (K.add K.one (K.neg (lam n))) (b n)) (hb0 : ∀ n, O.le K.zero (b n))
    (lm0 : ∀ n, O.le K.zero (lam n)) (n : Nat) :
    O.le (K.mul (K.mul (K.mul (C K p b n) (C K p b n)) (E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)))) (v 0))
      (K.mul (K.mul (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (v n))
        (E (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (Hr K (fun i => K.add (TwEnds.zz K h g u δ k M T i) (TwEnds.so K h v i)) n))))
        (K.mul (E (Hr K y n)) (E (Hr K y n)))) := by
  have yn := TwShift.nn K O h y κ hy y0 k0
  have r2 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (K.add (x n) (y n))) := fun n => of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (r1 n)) (yn n)) (by lib_ring)
  have hz : ∀ n, K.add (x (n + 1)) (y (n + 1)) = K.add (K.mul (K.mul (h n) (h n)) (K.add (x n) (y n))) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.add (l n) (K.neg (lam n))))) := fun n => by
    rw [hx, hy, hd]
    lib_ring
  have st := TwMode2.stp K O p b (fun i => K.add K.one (g i)) h (fun i => K.add (x i) (y i)) l lam (fun n => by
    refine Eq.trans ?_ (gh n)
    generalize h n = z
    generalize g n = z'
    lib_ring) hp hb hb0 lm0 hz r2 h1 C0 hp0
  have a := le_pi K O h1 (fun n => C K p b n) (fun i => K.add (K.add K.one (g i)) (K.add (x i) (y i))) rfl C0 (fun n => O.le_trans _ _ _ h1 (r2 n)) st n
  have b' := TwShift.prod K O x y h1 E Ea E0 E1 En (fun i => K.add K.one (g i)) yn r1 n
  have ab := O.le_trans _ _ _ a b'
  have g3 : ∀ n, O.le K.zero (K.add (K.add K.one (g n)) (x n)) := fun n => O.le_trans _ _ _ h1 (r1 n)
  have c := TwEnds.chain K O E Ea E0 E1 En h v x (fun i => K.add (K.add K.one (g i)) (x i)) (fun _ => K.zero) g u
    (fun n => K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n)))) δ k M s T h1 g0 hM h0 u0 v0 gh hu hv slow hs s0 hk T0 hT d0 (fun _ => rfl) hx r1
    (fun n => by
      rw [(pi_C K _ n).1]
      exact Pi_nn K O h1 _ g3 n) (fun n => by
      rw [(pi_C K _ n).1, (pi_C K _ n).2]
      exact O.le_refl _) n
  rw [(pi_C K _ n).1] at c
  have a2 := mul2 K O _ _ _ _ (C0 n) (C0 n) ab ab
  have e2 := O.mul_nonneg _ _ (En (Hr K y n)) (En (Hr K y n))
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (En (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n))) (v0 0)) (to_sub K O _ _ a2)) (O.mul_nonneg _ _ e2 (to_sub K O _ _ c))) ?_
  generalize E (Hr K y n) = z1
  generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)) = z2
  generalize E (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (Hr K (fun i => K.add (TwEnds.zz K h g u δ k M T i) (TwEnds.so K h v i)) n)) = z3
  generalize Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n = z4
  generalize Pg K (fun i => K.add K.one (g i)) n = z5
  generalize C K p b n = z6
  generalize v n = z7
  generalize v 0 = z8
  lib_ring

end TwLine
#print axioms TwLine.pi_C
#print axioms TwLine.le_pi
#print axioms TwLine.line

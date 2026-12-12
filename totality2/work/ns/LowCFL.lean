/-
  ns/LowCFL.lean — T37 cycle 846 (goal G556 = G546b): the weighted semi-implicit bound under the CFL-type condition
  4x_n ≤ 1 (x_n = hνk_n, all n < N), over any ordered ring without zero divisors (ℚ included). One step:
    4E' + 7G' ≤ 4E + G + 4R,   E = Σ w a², G = Σ w x a², R = 2hB + h Σ w (a' − a) N + 2 Σ w x (hN)²,
  given the rate bound Σ w a(−νka + N) ≤ B at the state (SemiWStep2 + LowSum + LowAssemble). Summed over time by
  TwoLevel: (4E_T + G_T) + 6 Σ G ≤ (4E_0 + G_0) + 4 Σ R.

  Lean 4 core plus ns/SemiWStep2, ns/LowSum, ns/LowAssemble, ns/TwoLevel, lib/RingTac.
    step_low    the one-step inequality in TwoLevel's form
-/
import ns.SemiWStep2
import ns.LowSum
import ns.TwoLevel

namespace LowCFL
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge SemiWStep2 LowSum LowAssemble TwoLevel

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem step_low (h10 : K.one ≠ K.zero) (w k a a' Nn : Nat → R) (h nu B : R) (N : Nat)
    (hh : O.nn h) (hw : ∀ n, O.nn (w n)) (hx : ∀ n, O.nn (K.mul h (K.mul nu (k n))))
    (h4 : ∀ n, Le K O.toCone (K.add (K.add (K.mul h (K.mul nu (k n))) (K.mul h (K.mul nu (k n))))
      (K.add (K.mul h (K.mul nu (k n))) (K.mul h (K.mul nu (k n))))) K.one)
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (K.mul h (K.mul nu (k n))) (K.add (a' n) (a n))))
      (K.mul h (Nn n)))
    (rate : Le K O.toCone (sumN K (fun n => K.mul (w n) (K.mul (a n) (K.add (K.neg (K.mul nu (K.mul (k n) (a n)))) (Nn n)))) N) B) :
    Le K O.toCone
      (K.add (c4 K (sumN K (fun n => K.mul (w n) (K.mul (a' n) (a' n))) N))
        (c7 K (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (a' n) (a' n)))) N)))
      (K.add (K.add (c4 K (sumN K (fun n => K.mul (w n) (K.mul (a n) (a n))) N))
          (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (a n) (a n)))) N))
        (c4 K (K.add (K.add (K.mul (m2 K h) B) (K.mul h (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N)))
          (m2 K (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n))))) N))))) := by
  have s1 := semi_wstep2 K O.toCone w k a a' Nn h nu B N hh st rate
  have s2 := low_sum K O w (fun n => K.mul h (K.mul nu (k n))) a a' Nn h N hw hx h4 st
  generalize hE' : sumN K (fun n => K.mul (w n) (K.mul (a' n) (a' n))) N = E' 
  generalize hE : sumN K (fun n => K.mul (w n) (K.mul (a n) (a n))) N = E
  generalize hG' : sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (a' n) (a' n)))) N = G' at s2 ⊢
  generalize hG : sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (a n) (a n)))) N = G at s2 ⊢
  -- convert s1 to LowAssemble's (i1)
  have eS : sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N = K.add E' (K.neg E) := by
    have t : K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N) E = E' := by
      rw [← hE, ← hE', ← sumN_add]; apply DyUnique.sumN_ext_g; intro n _; lib_ring
    have : sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N
        = K.add (K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N) E) (K.neg E) := by
      lib_ring
    rw [this, t]
  have eW : sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.add (K.mul (a' n) (a' n)) (K.mul (a' n) (a' n))))) N
      = m2 K G' := by
    rw [← hG', ← m2_sum]; apply DyUnique.sumN_ext_g; intro n _; unfold m2; lib_ring
  rw [eS, eW] at s1
  have asm := low_assemble K O h10 E E' G G' B
    (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N)
    (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N)
    (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (K.mul h (Nn n)) (K.mul h (Nn n))))) N) h
    (by
      have e : K.add (K.add (K.mul (m2 K h) B)
          (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N))
          (K.mul h (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N))
          = K.add (K.add (K.mul (K.add h h) B)
          (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N))
          (K.mul h (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N)) := rfl
      rw [e]; exact s1)
    s2
  cases asm with
  | intro d hd =>
    refine ⟨d, hd.1, ?_⟩
    have : K.add (K.add (c4 K E') (c7 K G')) d = K.add (K.add (m4 K E') (K.add (m4 K G') (K.add (m2 K G') G'))) d := by
      unfold c7 c6 c4 m4 m2; lib_ring
    rw [this, hd.2]; unfold c4 m4 m2; lib_ring

end Gen

end LowCFL

#print axioms LowCFL.step_low

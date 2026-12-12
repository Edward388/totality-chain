/-
  ym/ExpTailI — T45C-g5 step c11 (g5-4, part 1): the change of the integral I(F · E_N(X)) when the truncation order
  grows from N to N + d, over a code-indexed Haar structure (ym/HaarE).  With |F| ≤ C and |X_i| ≤ b_i certified
  and a tree e with nonnegative constants,
      |I(F · E_{N+d}(e(X))) − I(F · E_N(e(X)))| ≤ C · Σ_{j<d} c_{N+1+j} B^{N+1+j},   B = e(b),
  and |I(F · E_N(e(X)))| ≤ C · E_N(B).
    tailE, tailE_ev, tailE_pos    the tail tree Σ_{j<d} c_{N+1+j} e^{N+1+j}
    I_split                       I(F · E_{N+d}) = I(F · E_N) + I(F · tail)
    I_tail                        the first bound
    I_bound                       the second bound
  Lean 4 core only, no axioms.
-/
import ym.ExpProdTail

namespace ExpTailI

open YMChain HaarE BoundE LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (cf : Nat → R)

/-- the tail tree Σ_{j<d} c_{N+1+j} e^{N+1+j} -/
def tailE (N d : Nat) (e : PE R) : PE R :=
  sumE K (fun j => .mul (.c (cf (j + (N + 1)))) (powE K e (j + (N + 1)))) d

theorem tailE_ev (x : Nat → R) (N d : Nat) (e : PE R) :
    evR K x (tailE K cf N d e) = sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (evR K x e) (j + (N + 1)))) d := by
  unfold tailE
  rw [sumE_ev]
  refine sumR_ext K _ _ (fun j => ?_) d
  show K.mul (cf (j + (N + 1))) (evR K x (powE K e (j + (N + 1)))) = _
  rw [powE_ev]

theorem tailE_pos (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (N d : Nat) (e : PE R) (he : PosC K O e) :
    PosC K O (tailE K cf N d e) :=
  sumE_pos K O (fun j => .mul (.c (cf (j + (N + 1)))) (powE K e (j + (N + 1))))
    (fun j => (⟨hc _, powE_pos K O h1 e he _⟩ : O.le K.zero (cf (j + (N + 1))) ∧ PosC K O (powE K e (j + (N + 1))))) d

variable {G : Type} {L : Nat} (H : HaarE K O G L)

theorem I_split (F : H.A) (X : Nat → H.A) (e : PE R) (N d : Nat) :
    H.I (H.mul F (evA K O H X (expE K cf (N + d) e))) =
      K.add (H.I (H.mul F (evA K O H X (expE K cf N e)))) (H.I (H.mul F (evA K O H X (tailE K cf N d e)))) := by
  rw [← H.I_add]
  refine H.I_ext _ _ (fun y => ?_)
  rw [H.ev_mul, H.ev_add, H.ev_mul, H.ev_mul, ev_evA, ev_evA, ev_evA, expE_ev, expE_ev, ExpProdTail.tail_split,
    tailE_ev]
  generalize H.ev F y = f
  generalize expR K cf N (evR K (fun i => H.ev (X i) y) e) = a
  generalize sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (evR K (fun i => H.ev (X i) y) e) (j + (N + 1)))) d = s
  lib_ring

/-- **the change of the integral between truncation orders** -/
theorem I_tail (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (F : H.A) (C : R) (hF : Bd K O H C F)
    (b : Nat → R) (X : Nat → H.A) (hb : ∀ i, Bd K O H (b i) (X i)) (e : PE R) (he : PosC K O e) (N d : Nat) :
    O.le (K.neg (K.mul C (sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (evR K b e) (j + (N + 1)))) d)))
      (K.add (H.I (H.mul F (evA K O H X (expE K cf (N + d) e)))) (K.neg (H.I (H.mul F (evA K O H X (expE K cf N e)))))) ∧
    O.le (K.add (H.I (H.mul F (evA K O H X (expE K cf (N + d) e)))) (K.neg (H.I (H.mul F (evA K O H X (expE K cf N e))))))
      (K.mul C (sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (evR K b e) (j + (N + 1)))) d)) := by
  have bt := bd_evA K O H b X hb (tailE K cf N d e) (tailE_pos K O cf h1 hc N d e he)
  rw [tailE_ev] at bt
  have bI := bd_I K O H _ _ (bd_mul K O H _ _ _ _ hF bt)
  rw [I_split K O cf H F X e N d]
  have eq : K.add (K.add (H.I (H.mul F (evA K O H X (expE K cf N e)))) (H.I (H.mul F (evA K O H X (tailE K cf N d e)))))
      (K.neg (H.I (H.mul F (evA K O H X (expE K cf N e))))) = H.I (H.mul F (evA K O H X (tailE K cf N d e))) := by
    generalize H.I (H.mul F (evA K O H X (expE K cf N e))) = a
    generalize H.I (H.mul F (evA K O H X (tailE K cf N d e))) = t
    lib_ring
  rw [eq]
  exact bI

/-- **the size of the integral at one truncation order** -/
theorem I_bound (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (F : H.A) (C : R) (hF : Bd K O H C F)
    (b : Nat → R) (X : Nat → H.A) (hb : ∀ i, Bd K O H (b i) (X i)) (e : PE R) (he : PosC K O e) (N : Nat) :
    O.le (K.neg (K.mul C (expR K cf N (evR K b e)))) (H.I (H.mul F (evA K O H X (expE K cf N e)))) ∧
    O.le (H.I (H.mul F (evA K O H X (expE K cf N e)))) (K.mul C (expR K cf N (evR K b e))) := by
  have bt := bd_evA K O H b X hb (expE K cf N e) (expE_pos K O cf h1 hc N e he)
  rw [expE_ev] at bt
  exact bd_I K O H _ _ (bd_mul K O H _ _ _ _ hF bt)

end ExpTailI

#print axioms ExpTailI.tailE_ev
#print axioms ExpTailI.tailE_pos
#print axioms ExpTailI.I_split
#print axioms ExpTailI.I_tail
#print axioms ExpTailI.I_bound

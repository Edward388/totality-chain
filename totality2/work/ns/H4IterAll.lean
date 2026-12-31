/-
  ns/H4IterAll.lean — T37 goal G795cnR3-L-7d-2d-4 (all Picard iterates of the CN step stay in the H^4 ball): for a
  sequence of iterates b_0, b_1, ... with b_{j+1} the linear Crank-Nicolson step from a whose force F_j satisfies
  sum w3 |F_j|^2 <= sum w3 |Nl(b_j + a)|^2, if b_0 is in the ball
      2nu B4(b) + h nu^2 B5(b + a) <= 2 (2nu B4(a))
  and 12 c B4(a) <= nu^2 (c = c4 iota^2), then every b_j is in the ball (h4_iter_all), and so 2nu B4(b_j) <= 4nu B4(a)
  (h4_iter_b4). The step is ns/H4IterKeep.h4_iter_keep; the factor 2nu is cancelled by ns/EnstGlobal.le_of_mul_le.
    h4_iter_all   the ball at every iterate (induction on j)
    h4_iter_b4    the H^4 bound 2nu B4(b_j) <= 2 (2nu B4(a)) at every iterate
  Lean 4 core plus ns/H4IterKeep. Proofs by hand.
-/
import ns.H4IterKeep

namespace H4IterAll
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Every Picard iterate of the CN step stays in the H^4 ball.** -/
theorem h4_iter_all (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (a : I → V3 R) (b F : Nat → I → V3 R)
    (hF : ∀ j, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F j r) (F j r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r))) l))
    (st : ∀ j r, PlanarCN.StepV K h ν (wt K kz r) (b (j + 1) r) (a r) (F j r))
    (hb0 : Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b 0 p) (b 0 p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b 0 p) (a p)) (add3 K (b 0 p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))))
    (hsmall : Le K O.toCone (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))))
        (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) (K.mul ν ν)) :
    ∀ j, Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b j p) (b j p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b j p) (a p)) (add3 K (b j p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) := by
  intro j
  induction j with
  | zero => exact hb0
  | succ j ih =>
    exact le_of_mul_le K O (K.add ν ν) _ _ (O.nn_add _ _ hν hν) hν2
      (H4IterKeep.h4_iter_keep K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a (b (j + 1)) (b j) (F j) (hF j) (st j) ih hsmall)

/-- Dropping a nonnegative term: x + y <= z with y >= 0 gives x <= z. -/
theorem drop_nn (x y z : R) (hy : O.nn y) (h : Le K O.toCone (K.add x y) z) : Le K O.toCone x z := by
  cases h with
  | intro d hd =>
    refine ⟨K.add y d, O.nn_add _ _ hy hd.1, ?_⟩
    have e : K.add x (K.add y d) = K.add (K.add x y) d := by lib_ring
    rw [e]
    exact hd.2

include mul_inv h10 in
/-- **The H^4 bound at every Picard iterate: 2nu B4(b_j) <= 2 (2nu B4(a)).** -/
theorem h4_iter_b4 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (a : I → V3 R) (b F : Nat → I → V3 R)
    (hF : ∀ j, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F j r) (F j r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (b j q) (a q)) (fun q => add3 K (b j q) (a q)) r))) l))
    (st : ∀ j r, PlanarCN.StepV K h ν (wt K kz r) (b (j + 1) r) (a r) (F j r))
    (hb0 : Le K O.toCone (K.add (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b 0 p) (b 0 p))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b 0 p) (a p)) (add3 K (b 0 p) (a p)))) l)))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))))
    (hsmall : Le K O.toCone (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))))
        (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) (K.mul ν ν))
    (j : Nat) :
    Le K O.toCone (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (b j p) (b j p))) l))
      (K.mul (K.add K.one K.one) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have nB5 : O.nn (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (b j p) (a p)) (add3 K (b j p) (a p)))) l)) :=
    O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq _))
      (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l)
  exact drop_nn K O _ _ _ nB5 (h4_iter_all K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 a b F hF st hb0 hsmall j)

end Gen
end H4IterAll

#print axioms H4IterAll.h4_iter_all
#print axioms H4IterAll.drop_nn
#print axioms H4IterAll.h4_iter_b4

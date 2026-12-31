/-
  ns/WtMono.lean — T37 goal G795cnR3-L-7c (all Sobolev sums are small once the top one is): on modes with |p| >= 1
  the weight wt = |p|^2 is >= 1, so every lower weighted sum is at most the |p|^10-weighted sum
    sum |a|^2, sum |p|^2 |a|^2, sum |p|^4 |a|^2, sum |p|^6 |a|^2, sum |p|^8 |a|^2  <=  B5 = sum |p|^10 |a|^2
  (b_le_b5). With ns/EventH5.event_h5 (B5 small at one step after t4) this gives a single time at which all the
  restart sizes of ns/WienerHs are small (EventSmallHs), uniformly in the box and the step.
    up, upE   x <= w x for w >= 1, x >= 0
    pr        the five pointwise bounds by (W W w3) d, for W >= 1 and w3 = W W W
    b_le_b5   the five sums are at most B5
  Lean 4 core plus ns/CFLDecayG, ns/ForceH4, ns/TriadSum. Proofs by hand.
-/
import ns.CFLDecayG
import ns.ForceH4
import ns.TriadSum

namespace WtMono
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin ForceH4

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

/-- x <= w x for w >= 1 and x >= 0. -/
theorem up (w x : R) (hw : Le K O.toCone K.one w) (hx : O.nn x) : Le K O.toCone x (K.mul w x) :=
  le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_mul_right' K O.toCone hw hx)

/-- x <= y when y = w x, w >= 1, x >= 0. -/
theorem upE (w x y : R) (hw : Le K O.toCone K.one w) (hx : O.nn x) (e : K.mul w x = y) : Le K O.toCone x y :=
  le_trans' K O.toCone _ _ _ (up K O w x hw hx) ⟨K.zero, O.nn_zero, by rw [add_zero' K]; exact e⟩

/-- **The five pointwise bounds.** -/
theorem pr (W w3v d : R) (hW : Le K O.toCone K.one W) (nW : O.nn W) (nd : O.nn d)
    (e3 : w3v = K.mul (K.mul W W) W) :
    Le K O.toCone d (K.mul (K.mul (K.mul W W) w3v) d) ∧ Le K O.toCone (K.mul W d) (K.mul (K.mul (K.mul W W) w3v) d) ∧ Le K O.toCone (K.mul (K.mul W W) d) (K.mul (K.mul (K.mul W W) w3v) d) ∧
      Le K O.toCone (K.mul w3v d) (K.mul (K.mul (K.mul W W) w3v) d) ∧ Le K O.toCone (K.mul (K.mul W w3v) d) (K.mul (K.mul (K.mul W W) w3v) d) := by
  have n3 : O.nn w3v := by
    rw [e3]
    exact O.nn_mul _ _ (O.nn_mul _ _ nW nW) nW
  have r4 : Le K O.toCone (K.mul (K.mul W w3v) d) (K.mul (K.mul (K.mul W W) w3v) d) :=
    upE K O W _ _ hW (O.nn_mul _ _ (O.nn_mul _ _ nW n3) nd) (by lib_ring)
  have r3 : Le K O.toCone (K.mul w3v d) (K.mul (K.mul (K.mul W W) w3v) d) :=
    le_trans' K O.toCone _ _ _ (upE K O W _ (K.mul (K.mul W w3v) d) hW (O.nn_mul _ _ n3 nd) (by lib_ring)) r4
  have r2 : Le K O.toCone (K.mul (K.mul W W) d) (K.mul (K.mul (K.mul W W) w3v) d) :=
    le_trans' K O.toCone _ _ _ (upE K O W _ (K.mul w3v d) hW (O.nn_mul _ _ (O.nn_mul _ _ nW nW) nd)
      (by rw [e3]; lib_ring)) r3
  have r1 : Le K O.toCone (K.mul W d) (K.mul (K.mul (K.mul W W) w3v) d) :=
    le_trans' K O.toCone _ _ _ (upE K O W _ (K.mul (K.mul W W) d) hW (O.nn_mul _ _ nW nd) (by lib_ring)) r2
  have r0 : Le K O.toCone d (K.mul (K.mul (K.mul W W) w3v) d) :=
    le_trans' K O.toCone _ _ _ (upE K O W _ (K.mul W d) hW nd rfl) r1
  exact ⟨r0, r1, r2, r3, r4⟩

/-- **Every lower weighted sum is at most the |p|^10-weighted sum.** -/
theorem b_le_b5 (l : List I) (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun p => dot3 K (a p) (a p)) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) ∧
    Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (a p) (a p))) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) ∧
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) ∧
    Le K O.toCone (lsum K (fun p => K.mul (w3 K kz p) (dot3 K (a p) (a p))) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) ∧
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l) := by
  have P := fun p => pr K O (wt K kz p) (w3 K kz p) (dot3 K (a p) (a p)) (CFLDecayG.wt_ge_one K O kz p (h1 p))
    (dot3_nn K O.toCone _) (dot3_nn K O.toCone _) rfl
  exact ⟨TriadSum.lsum_le K O.toCone _ _ (fun p => (P p).1) l,
    TriadSum.lsum_le K O.toCone _ _ (fun p => (P p).2.1) l,
    TriadSum.lsum_le K O.toCone _ _ (fun p => (P p).2.2.1) l,
    TriadSum.lsum_le K O.toCone _ _ (fun p => (P p).2.2.2.1) l,
    TriadSum.lsum_le K O.toCone _ _ (fun p => (P p).2.2.2.2) l⟩

end Gen

end WtMono

#print axioms WtMono.up
#print axioms WtMono.upE
#print axioms WtMono.pr
#print axioms WtMono.b_le_b5

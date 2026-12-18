/-
  ns/Triad2D.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, the triad identity): for integer modes with
  p + q + r = 0 in the first two coordinates and two-dimensional divergence-free modes given by stream
  coefficients, u_k = psi_k (-k_2, k_1, 0) (sperp), the |k|^2-weighted cyclic triad sum vanishes:
      (|r|^2 - |q|^2) tri q u_p u_q u_r + (|p|^2 - |r|^2) tri r u_q u_r u_p + (|q|^2 - |p|^2) tri p u_r u_p u_q = 0
  (tri of ns/Triad, |k|^2 = k_1^2 + k_2^2 = k2q). Each term is D Re[i psi_p psi_q psi_r] times (|r|^2 - |q|^2)(q.r)
  and its cyclic images, with D = p x q = q x r = r x p, and the cyclic sum of (|r|^2 - |q|^2)(q.r) is zero.
  This is the pointwise step of the enstrophy balance sum |k|^2 <u_k, N(u)_k> = 0 for two-dimensional data (the
  pairs exchanging q and r reduce to the weight differences by ns/Triad.tri_sum).
    sperp      the mode psi (-k_2, k_1, 0)
    k2q        k_1^2 + k_2^2
    cyc_zero   the statement
    pair_w     a pair exchanging q and r reduces to the weight difference (ns/Triad.tri_sum)
  The unfolded form in the proof is printed by tools/tri2d_gen.py. Lean 4 core plus ns/Triad. Proofs by hand.
-/
import ns.Triad

namespace Triad2D
open LibRat LibRing LibInt GalerkinQ Triad

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The two-dimensional divergence-free mode psi (-k_2, k_1, 0). -/
def sperp (k : K3) (s : Cx) : V := ⟨csc (negQ (qI k.2.1)) s, csc (qI k.1) s, cz⟩

/-- k_1^2 + k_2^2. -/
def k2q (k : K3) : Q := A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The weighted cyclic triad sum vanishes in two dimensions.** -/
theorem cyc_zero (p q r : K3) (α β γ : Cx) (h1 : r.1 = -p.1 - q.1) (h2 : r.2.1 = -p.2.1 - q.2.1) :
    A (A (M (A (k2q r) (N (k2q q))) (tri q (sperp p α) (sperp q β) (sperp r γ)))
        (M (A (k2q p) (N (k2q r))) (tri r (sperp q β) (sperp r γ) (sperp p α))))
      (M (A (k2q q) (N (k2q p))) (tri p (sperp r γ) (sperp p α) (sperp q β))) = ratR.zero := by
  have e1 : qI r.1 = A (N (qI p.1)) (N (qI q.1)) := by rw [h1]; exact qI_split _ _
  have e2 : qI r.2.1 = A (N (qI p.2.1)) (N (qI q.2.1)) := by rw [h2]; exact qI_split _ _
  show (A (A (M (A (A (M (qI r.1) (qI r.1)) (M (qI r.2.1) (qI r.2.1))) (N (A (M (qI q.1) (qI q.1)) (M (qI q.2.1) (qI q.2.1))))) (A (M (N (A (A (M (qI q.1) (M (N (qI p.2.1)) α.im)) (M (qI q.2.1) (M (qI p.1) α.im))) (M (qI q.2.2) ratR.zero))) (A (A (A (M (M (N (qI q.2.1)) β.re) (M (N (qI r.2.1)) γ.re)) (N (M (M (N (qI q.2.1)) β.im) (M (N (qI r.2.1)) γ.im)))) (A (M (M (qI q.1) β.re) (M (qI r.1) γ.re)) (N (M (M (qI q.1) β.im) (M (qI r.1) γ.im))))) (A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero))))) (N (M (A (A (M (qI q.1) (M (N (qI p.2.1)) α.re)) (M (qI q.2.1) (M (qI p.1) α.re))) (M (qI q.2.2) ratR.zero)) (A (A (A (M (M (N (qI q.2.1)) β.re) (M (N (qI r.2.1)) γ.im)) (M (M (N (qI q.2.1)) β.im) (M (N (qI r.2.1)) γ.re))) (A (M (M (qI q.1) β.re) (M (qI r.1) γ.im)) (M (M (qI q.1) β.im) (M (qI r.1) γ.re)))) (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero))))))) (M (A (A (M (qI p.1) (qI p.1)) (M (qI p.2.1) (qI p.2.1))) (N (A (M (qI r.1) (qI r.1)) (M (qI r.2.1) (qI r.2.1))))) (A (M (N (A (A (M (qI r.1) (M (N (qI q.2.1)) β.im)) (M (qI r.2.1) (M (qI q.1) β.im))) (M (qI r.2.2) ratR.zero))) (A (A (A (M (M (N (qI r.2.1)) γ.re) (M (N (qI p.2.1)) α.re)) (N (M (M (N (qI r.2.1)) γ.im) (M (N (qI p.2.1)) α.im)))) (A (M (M (qI r.1) γ.re) (M (qI p.1) α.re)) (N (M (M (qI r.1) γ.im) (M (qI p.1) α.im))))) (A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero))))) (N (M (A (A (M (qI r.1) (M (N (qI q.2.1)) β.re)) (M (qI r.2.1) (M (qI q.1) β.re))) (M (qI r.2.2) ratR.zero)) (A (A (A (M (M (N (qI r.2.1)) γ.re) (M (N (qI p.2.1)) α.im)) (M (M (N (qI r.2.1)) γ.im) (M (N (qI p.2.1)) α.re))) (A (M (M (qI r.1) γ.re) (M (qI p.1) α.im)) (M (M (qI r.1) γ.im) (M (qI p.1) α.re)))) (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)))))))) (M (A (A (M (qI q.1) (qI q.1)) (M (qI q.2.1) (qI q.2.1))) (N (A (M (qI p.1) (qI p.1)) (M (qI p.2.1) (qI p.2.1))))) (A (M (N (A (A (M (qI p.1) (M (N (qI r.2.1)) γ.im)) (M (qI p.2.1) (M (qI r.1) γ.im))) (M (qI p.2.2) ratR.zero))) (A (A (A (M (M (N (qI p.2.1)) α.re) (M (N (qI q.2.1)) β.re)) (N (M (M (N (qI p.2.1)) α.im) (M (N (qI q.2.1)) β.im)))) (A (M (M (qI p.1) α.re) (M (qI q.1) β.re)) (N (M (M (qI p.1) α.im) (M (qI q.1) β.im))))) (A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero))))) (N (M (A (A (M (qI p.1) (M (N (qI r.2.1)) γ.re)) (M (qI p.2.1) (M (qI r.1) γ.re))) (M (qI p.2.2) ratR.zero)) (A (A (A (M (M (N (qI p.2.1)) α.re) (M (N (qI q.2.1)) β.im)) (M (M (N (qI p.2.1)) α.im) (M (N (qI q.2.1)) β.re))) (A (M (M (qI p.1) α.re) (M (qI q.1) β.im)) (M (M (qI p.1) α.im) (M (qI q.1) β.re)))) (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)))))))) = ratR.zero
  rw [e1, e2]
  lib_ring

/-- **The weighted pair**: exchanging q and r in a triad with p . a = 0 leaves the weight difference,
wr tri q a b c + wq tri r a c b = (wr - wq) tri q a b c. -/
theorem pair_w (a b c : V) (p q r : K3) (hp : kdot p a = cz) (h1 : q.1 = -p.1 - r.1)
    (h2 : q.2.1 = -p.2.1 - r.2.1) (h3 : q.2.2 = -p.2.2 - r.2.2) (wq wr : Q) :
    A (M wr (tri q a b c)) (M wq (tri r a c b)) = M (A wr (N wq)) (tri q a b c) := by
  have e := tri_sum a b c p q r h1 h2 h3
  rw [tri_zero p a b c hp] at e
  have e2 : tri r a c b = A (A (tri q a b c) (tri r a c b)) (N (tri q a b c)) := by
    generalize tri q a b c = u
    generalize tri r a c b = v
    lib_ring
  rw [e2, e]
  generalize tri q a b c = u
  lib_ring

end Triad2D

#print axioms Triad2D.sperp
#print axioms Triad2D.k2q
#print axioms Triad2D.cyc_zero
#print axioms Triad2D.pair_w

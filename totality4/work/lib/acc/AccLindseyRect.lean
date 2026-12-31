/-
  lib/acc/AccLindseyRect.lean — T46 shared library, P vs NP cell 5' (round 1577, route F1 step 6d). The rectangle
  form of the two-player bound, over any commutative ring with a positive cone. sL_le: termwise f <= g gives
  sum f <= sum g. For phi^2 <= 1 and psi^2 <= 1 on {0,1}^n,
    (sum_u phi u * sum_v psi v * sgn (ipL u v))^2 <= 2^n * (2^n * 2^n)                     (lindsey_rect)
  so every rectangle phi(u) psi(v) with values in [-1,1] has correlation at most 2^(-n/2) with (-1)^IP.
  Uses lindsey (AccLindsey) and le_trans', mul_le (AccDiscIter).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLindsey
namespace LibAccLindseyRect
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep
open LibAccGipBias (sgn allV tk cnt_allV)
open LibAccIpOrth (ipL)
open LibAccDiscIter (le_trans' mul_le)

variable {R : Type} (K : CRing R)

theorem sL_le {X : Type} (P : Pos K) (f g : X → R) (h : ∀ x, P.nn (sub K (g x) (f x))) :
    ∀ l : List X, P.nn (sub K (sL K g l) (sL K f l))
  | [] => by
    have e : sub K (sL K g []) (sL K f []) = K.zero := by show sub K K.zero K.zero = K.zero; lib_ring
    rw [e]; exact P.nn_zero
  | x :: l => by
    have e : sub K (sL K g (x :: l)) (sL K f (x :: l)) = K.add (sub K (g x) (f x)) (sub K (sL K g l) (sL K f l)) := by
      show sub K (K.add (g x) (sL K g l)) (K.add (f x) (sL K f l)) = _
      lib_ring
    rw [e]; exact P.nn_add _ _ (h x) (sL_le P f g h l)

theorem tk_nn (P : Pos K) : ∀ n, P.nn (tk K n)
  | 0 => by
    have e : K.one = K.mul K.one K.one := by lib_ring
    show P.nn K.one
    rw [e]; exact P.nn_sq _
  | n + 1 => P.nn_add _ _ (tk_nn P n) (tk_nn P n)

/-- **lindsey_rect**: a [-1,1] rectangle has squared correlation at most 2^(3n) with (-1)^IP. -/
theorem lindsey_rect (P : Pos K) (n : Nat) (phi psi : List Bool → R)
    (hphi : ∀ u, P.nn (sub K K.one (K.mul (phi u) (phi u))))
    (hpsi : ∀ v, P.nn (sub K K.one (K.mul (psi v) (psi v)))) :
    P.nn (sub K (K.mul (tk K n) (K.mul (tk K n) (tk K n)))
      (K.mul (sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipL u v))) (allV n))) (allV n))
             (sL K (fun u => K.mul (phi u) (sL K (fun v => K.mul (psi v) (sgn K (ipL u v))) (allV n))) (allV n)))) := by
  have h1 := LibAccLindsey.lindsey K P n phi psi hphi
  have hs := sL_le K P (fun v => K.mul (psi v) (psi v)) (fun _ => K.one) hpsi (allV n)
  rw [cnt_allV] at hs
  have h2 := mul_le K P (tk K n) _ _ (tk_nn K P n) hs
  have h3 := mul_le K P (tk K n) _ _ (tk_nn K P n) h2
  exact le_trans' K P _ _ _ h1 h3

end LibAccLindseyRect

#print axioms LibAccLindseyRect.sL_le
#print axioms LibAccLindseyRect.tk_nn
#print axioms LibAccLindseyRect.lindsey_rect

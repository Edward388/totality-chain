/-
  ns/SemiWDy.lean — T37 cycle 823 (goal G534): the weighted semi-implicit step for the dyadic model, over any ring
  with a positive cone (ℚ included): SemiWStep with its rate hypothesis supplied by DyadicLarge.rate_bound
  (large-data head bound at the state a). With Δ_n = a'(n+1) − a(n+1), x_n = hνk_{n+1}:
    Σ w_{n+1}(a'(n+1)² − a(n+1)²) ≤ 2h·B_head + Σ w_{n+1} x_n Δ_n² + h Σ w_{n+1} Δ_n dyN(c, a)_n,
  B_head = Σ_{n<N} [n < n0] q_n E A  (the same head constant as in the CN large-data bound).

  Lean 4 core plus ns/SemiWStep (semi_wstep), ns/DyadicLarge (rate_bound).
-/
import ns.SemiWStep

namespace SemiWDy
open DetChain NSChain LibRing DyadicLarge SemiWStep

theorem semi_wdy {R : Type} (K : CRing R) (P : Cone K) (w c k a a' M : Nat → R) (h nu A E : R) (n0 N : Nat)
    (hw : ∀ n, P.nn (w n)) (hk : ∀ n, P.nn (k n)) (hh : P.nn h) (hnu : P.nn nu)
    (st : ∀ n, K.add (a' (n + 1)) (K.neg (a (n + 1))) = K.add (K.neg (K.mul (K.mul h (K.mul nu (k (n + 1))))
      (K.add (a' (n + 1)) (a (n + 1))))) (K.mul h (dyN K c a n)))
    (h0 : a 0 = K.zero) (hN : a (N + 1) = K.zero)
    (hq : ∀ n, P.nn (qq K w c n))
    (hcrit : ∀ n, n0 ≤ n → K.mul (qq K w c n) (M n) = K.mul nu (K.mul (w n) (k n)))
    (htail : ∀ n, n0 ≤ n → Le K P (a (n + 1)) (M n))
    (hA : ∀ n, Le K P (a (n + 1)) A) (hAnn : P.nn A)
    (hE : ∀ n, Le K P (K.mul (a n) (a n)) E) :
    Le K P (sumN K (fun n => K.mul (w (n + 1)) (K.add (K.mul (a' (n + 1)) (a' (n + 1))) (K.neg (K.mul (a (n + 1)) (a (n + 1)))))) N)
      (K.add (K.add (K.mul (K.add h h) (sumN K (fun n => if n < n0 then K.mul (qq K w c n) (K.mul E A) else K.zero) N))
          (sumN K (fun n => K.mul (w (n + 1)) (K.mul (K.mul h (K.mul nu (k (n + 1))))
            (K.mul (K.add (a' (n + 1)) (K.neg (a (n + 1)))) (K.add (a' (n + 1)) (K.neg (a (n + 1))))))) N))
        (K.mul h (sumN K (fun n => K.mul (w (n + 1)) (K.mul (K.add (a' (n + 1)) (K.neg (a (n + 1)))) (dyN K c a n))) N))) :=
  semi_wstep K P (fun n => w (n + 1)) (fun n => k (n + 1)) (fun n => a (n + 1)) (fun n => a' (n + 1)) (fun n => dyN K c a n)
    h nu _ N (fun n => hw (n + 1)) (fun n => hk (n + 1)) hh hnu st
    (rate_bound K P w c k a M nu A E n0 N h0 hN hq hcrit htail hA hAnn hE
      (fun n => P.nn_mul _ _ hnu (P.nn_mul _ _ (hw n) (P.nn_mul _ _ (hk n) (P.nn_sq _)))))

end SemiWDy

#print axioms SemiWDy.semi_wdy

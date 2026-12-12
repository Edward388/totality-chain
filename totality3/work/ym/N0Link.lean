/-
  ym/N0Link — T45, G78m 6f-A′-1d: the two halves of N0Split in the forms of GaussVar2 and ThetaBound3 / ThetaDBound3.
    fF_eq   U_N(fF x) = ϑ₃⁽ᴺ⁾(x) − (1 − x²) V_N(x)
    F_low   U_N(fF x) ≥ Σ_{M<N} wl x M                    (GaussVar2.var_low; boundary terms ≥ 0)
    gA_eq   T_N(gA x) = (1 + x²) T_N(c² x^{c²}) − ϑ₄⁽ᴺ⁾(x)
    n0_low  4 Σ_{m<J} pairT x m ≥ W(2J+1) + (1 + x²) T_{2J+1}(c² x^{c²}) − ϑ₄⁽²ᴶ⁺¹⁾(x)
  Lean 4 core only, no axioms.
-/
import ym.N0Split
import ym.GaussVar2

namespace N0Link

open YMChain LinkIntegral SU2Char N0Split GaussVar GaussVar2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- U_N(fF x) = ϑ₃⁽ᴺ⁾(x) − (1 − x²) V_N -/
theorem fF_eq (x : R) : ∀ N, AltDiff.tU K (fF K x) N
    = K.add (AltDiff.tU K (fun c => pwR K x (c * c)) N) (K.neg (K.mul (K.add K.one (K.neg (K.mul x x))) (V K x N)))
  | 0 => by
    show K.mul (pwR K x (0 * 0)) (K.add K.one (K.neg (K.mul (cN K (0 * 0)) (K.add K.one (K.neg (K.mul x x))))))
      = K.add (pwR K x (0 * 0)) (K.neg (K.mul (K.add K.one (K.neg (K.mul x x))) K.zero))
    show K.mul (pwR K x (0 * 0)) (K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg (K.mul x x))))))
      = K.add (pwR K x (0 * 0)) (K.neg (K.mul (K.add K.one (K.neg (K.mul x x))) K.zero))
    generalize pwR K x (0 * 0) = p
    lib_ring
  | N + 1 => by
    have ih := fF_eq x N
    show K.add (AltDiff.tU K (fF K x) N) (K.mul (AltDiff.two K) (K.mul (pwR K x ((N + 1) * (N + 1)))
        (K.add K.one (K.neg (K.mul (cN K ((N + 1) * (N + 1))) (K.add K.one (K.neg (K.mul x x))))))))
      = K.add (K.add (AltDiff.tU K (fun c => pwR K x (c * c)) N) (K.mul (AltDiff.two K) (pwR K x ((N + 1) * (N + 1)))))
        (K.neg (K.mul (K.add K.one (K.neg (K.mul x x))) (K.add (V K x N)
          (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1))) (pwR K x ((N + 1) * (N + 1))))))))
    rw [ih, SU2CharExp.cN_mul K (N + 1) (N + 1)]
    generalize AltDiff.tU K (fun c => pwR K x (c * c)) N = T
    generalize V K x N = v
    generalize cN K (N + 1) = c
    generalize pwR K x ((N + 1) * (N + 1)) = p
    show K.add (K.add T (K.neg (K.mul (K.add K.one (K.neg (K.mul x x))) v)))
        (K.mul (K.add K.one K.one) (K.mul p (K.add K.one (K.neg (K.mul (K.mul c c) (K.add K.one (K.neg (K.mul x x))))))))
      = K.add (K.add T (K.mul (K.add K.one K.one) p))
        (K.neg (K.mul (K.add K.one (K.neg (K.mul x x))) (K.add v (K.mul (K.add K.one K.one) (K.mul (K.mul c c) p)))))
    lib_ring

/-- **F part ≥ slack sum** -/
theorem F_low (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat) :
    O.le (W K x N) (AltDiff.tU K (fF K x) N) := by
  have v := var_low K O h1 x hx0 hx1 N
  have b1 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (N + 1)) (ThetaDup5.pw_nn K O x hx0 h1 (N * N))
  have b2 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 N) (ThetaDup5.pw_nn K O x hx0 h1 ((N + 1) * (N + 1)))
  rw [fF_eq K x N]
  generalize AltDiff.tU K (fun c => pwR K x (c * c)) N = T at v ⊢
  generalize K.mul (K.add K.one (K.neg (K.mul x x))) (V K x N) = Z at v ⊢
  generalize K.mul (cN K (N + 1)) (pwR K x (N * N)) = B1 at v b1
  generalize K.mul (cN K N) (pwR K x ((N + 1) * (N + 1))) = B2 at v b2
  generalize W K x N = w at v ⊢
  apply ThetaLow.le_of_sub K O
  have s := AltSum.le_sub K O _ _ v
  have t := O.add_le_add _ _ _ _ s (O.add_le_add _ _ _ _ b1 b2)
  rw [K.zero_add, K.zero_add] at t
  rw [show K.add (K.add T (K.neg Z)) (K.neg w)
    = K.add (K.add T (K.neg (K.add (K.add Z (K.add B1 B2)) w))) (K.add B1 B2) by lib_ring]
  exact t

/-- T_N(gA x) = (1 + x²) T_N(c² x^{c²}) − ϑ₄⁽ᴺ⁾(x) -/
theorem gA_eq (x : R) : ∀ N, AltDiff.tS K (gA K x) N
    = K.add (K.mul (K.add K.one (K.mul x x)) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N))
        (K.neg (AltDiff.tS K (fun c => pwR K x (c * c)) N))
  | 0 => by
    show K.mul (pwR K x (0 * 0)) (K.add (K.mul (K.add K.one (K.mul x x)) (cN K (0 * 0))) (K.neg K.one))
      = K.add (K.mul (K.add K.one (K.mul x x)) (K.mul (cN K (0 * 0)) (pwR K x (0 * 0)))) (K.neg (pwR K x (0 * 0)))
    generalize pwR K x (0 * 0) = p
    generalize cN K (0 * 0) = c
    lib_ring
  | N + 1 => by
    have ih := gA_eq x N
    show K.add (AltDiff.tS K (gA K x) N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1))
        (K.mul (pwR K x ((N + 1) * (N + 1))) (K.add (K.mul (K.add K.one (K.mul x x)) (cN K ((N + 1) * (N + 1)))) (K.neg K.one)))))
      = K.add (K.mul (K.add K.one (K.mul x x)) (K.add (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N)
            (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (K.mul (cN K ((N + 1) * (N + 1))) (pwR K x ((N + 1) * (N + 1))))))))
        (K.neg (K.add (AltDiff.tS K (fun c => pwR K x (c * c)) N)
          (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (pwR K x ((N + 1) * (N + 1)))))))
    rw [ih]
    generalize AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N = B
    generalize AltDiff.tS K (fun c => pwR K x (c * c)) N = b
    generalize AltDiff.sg K (N + 1) = g
    generalize cN K ((N + 1) * (N + 1)) = c
    generalize pwR K x ((N + 1) * (N + 1)) = p
    show K.add (K.add (K.mul (K.add K.one (K.mul x x)) B) (K.neg b))
        (K.mul (K.add K.one K.one) (K.mul g (K.mul p (K.add (K.mul (K.add K.one (K.mul x x)) c) (K.neg K.one)))))
      = K.add (K.mul (K.add K.one (K.mul x x)) (K.add B (K.mul (K.add K.one K.one) (K.mul g (K.mul c p)))))
        (K.neg (K.add b (K.mul (K.add K.one K.one) (K.mul g p))))
    lib_ring

/-- **n = 0 lower bound**: 4 Σ pairT ≥ W(2J+1) + (1 + x²) T(c² x^{c²}) − ϑ₄ -/
theorem n0_low (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (J : Nat) :
    O.le (K.add (W K x (2 * J + 1))
        (K.add (K.mul (K.add K.one (K.mul x x)) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) (2 * J + 1)))
          (K.neg (AltDiff.tS K (fun c => pwR K x (c * c)) (2 * J + 1)))))
      (K.mul (K.mul (AltDiff.two K) (AltDiff.two K)) (sumT K x J)) := by
  rw [← split K x J, ← gA_eq K x (2 * J + 1)]
  exact O.add_le_add _ _ _ _ (F_low K O h1 x hx0 hx1 (2 * J + 1)) (O.le_refl _)

end N0Link

#print axioms N0Link.fF_eq
#print axioms N0Link.F_low
#print axioms N0Link.gA_eq
#print axioms N0Link.n0_low

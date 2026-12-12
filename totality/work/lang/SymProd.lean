/-
  lang/SymProd — T49 (general ℓ, symbol form): **the Stickelberger-weighted product of the P_c symbols
  is the P_1 symbol**.
  Over ℤ/ℓ (ℓ = m + 3 prime): if the symbol of q at P_c is ζ^(k_c), then the base change ζ ↦ z^c gives
  c·k_c = j (j the exponent at P_1). With v_(P_c)(A) = ℓ − 1 − c (lang/ValC5) the exponent of the
  product Π_c (q/P_c)^(v_c) is Σ_c k_c (ℓ − 1 − c) ≡ Σ_c k_c (−1 − c), and
    k_form      x ≠ 0 ⇒ k_x = j·x^(ℓ−2);  k_0 = 0                   (Fermat: x^(ℓ−2)·x = 1)
    sum_k       Σ_x k_x = 0                                         (power sum of exponent ℓ − 2)
    sum_xk      Σ_x x·k_x = −j                                      (top power sum)
    sym_exp     Σ_x k_x·(−1 − x) = j
    weight      v + c + 1 = ℓ ⇒ v ≡ −1 − c (mod ℓ)
  Test: work/data/t49/symprod_test.py (ℓ = 3, 5, 7, 11, 13; 2376 cases, 0 mismatches).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.PowerSum
import lib.RingTac

namespace SymProd

open FTAChain ZMod YMChain FiniteRecChain

variable (m : Nat) (hpr : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)

theorem sumK_negZ {A : Type} (K : DetChain.CRing (Zp (m + 1 + 1))) (f : A → Zp (m + 1 + 1)) :
    ∀ l : List A, sumK K (fun a => K.neg (f a)) l = K.neg (sumK K f l)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | a :: l => by
    show K.add (K.neg (f a)) (sumK K (fun a => K.neg (f a)) l) = K.neg (K.add (f a) (sumK K f l))
    rw [sumK_negZ K f l]; lib_ring

theorem pw_zero_succ (n : Nat) :
    Frobenius.pw (ring (m + 1 + 1)) (ring (m + 1 + 1)).zero (n + 1) = (ring (m + 1 + 1)).zero := by
  show (ring (m + 1 + 1)).mul (Frobenius.pw (ring (m + 1 + 1)) (ring (m + 1 + 1)).zero n) (ring (m + 1 + 1)).zero
    = (ring (m + 1 + 1)).zero
  lib_ring

include hpr in
/-- **k_x = j·x^(ℓ−2)** for every x, when x·k_x = j (x ≠ 0) and k_0 = 0. -/
theorem k_form (j : Zp (m + 1 + 1)) (k : Zp (m + 1 + 1) → Zp (m + 1 + 1))
    (hk : ∀ x, x ≠ (ring (m + 1 + 1)).zero → (ring (m + 1 + 1)).mul x (k x) = j)
    (hk0 : k (ring (m + 1 + 1)).zero = (ring (m + 1 + 1)).zero) (x : Zp (m + 1 + 1)) :
    k x = (ring (m + 1 + 1)).mul j (Frobenius.pw (ring (m + 1 + 1)) x (m + 1)) := by
  match decEq x (ring (m + 1 + 1)).zero with
  | isTrue h =>
    rw [h, hk0, pw_zero_succ m m]
    lib_ring
  | isFalse h =>
    have hinv := inv_exists (m + 1) hpr x h
    calc k x = (ring (m + 1 + 1)).mul (k x) (ring (m + 1 + 1)).one := by lib_ring
      _ = (ring (m + 1 + 1)).mul (k x)
          ((ring (m + 1 + 1)).mul (Frobenius.pw (ring (m + 1 + 1)) x (m + 1)) x) := by rw [hinv]
      _ = (ring (m + 1 + 1)).mul ((ring (m + 1 + 1)).mul x (k x)) (Frobenius.pw (ring (m + 1 + 1)) x (m + 1)) := by
          lib_ring
      _ = (ring (m + 1 + 1)).mul j (Frobenius.pw (ring (m + 1 + 1)) x (m + 1)) := by rw [hk x h]

include hpr in
/-- **Σ_x k_x = 0**. -/
theorem sum_k (j : Zp (m + 1 + 1)) (k : Zp (m + 1 + 1) → Zp (m + 1 + 1))
    (hk : ∀ x, x ≠ (ring (m + 1 + 1)).zero → (ring (m + 1 + 1)).mul x (k x) = j)
    (hk0 : k (ring (m + 1 + 1)).zero = (ring (m + 1 + 1)).zero) :
    sumK (ring (m + 1 + 1)) k (CMInert.allZ (m + 1 + 1) (m + 1 + 1 + 1)) = (ring (m + 1 + 1)).zero := by
  rw [sumK_ext (ring (m + 1 + 1)) k _ (k_form m hpr j k hk hk0), ← mul_sumK,
    PowerSum.power_sum_zero (m + 1) hpr m (Nat.le_refl _)]
  lib_ring

include hpr in
/-- **Σ_x x·k_x = −j**. -/
theorem sum_xk (j : Zp (m + 1 + 1)) (k : Zp (m + 1 + 1) → Zp (m + 1 + 1))
    (hk : ∀ x, x ≠ (ring (m + 1 + 1)).zero → (ring (m + 1 + 1)).mul x (k x) = j)
    (hk0 : k (ring (m + 1 + 1)).zero = (ring (m + 1 + 1)).zero) :
    sumK (ring (m + 1 + 1)) (fun x => (ring (m + 1 + 1)).mul x (k x)) (CMInert.allZ (m + 1 + 1) (m + 1 + 1 + 1))
      = (ring (m + 1 + 1)).neg j := by
  have hx : ∀ x, (ring (m + 1 + 1)).mul x (k x)
      = (ring (m + 1 + 1)).mul j (Frobenius.pw (ring (m + 1 + 1)) x (m + 1 + 1)) := fun x => by
    rw [k_form m hpr j k hk hk0 x]
    show (ring (m + 1 + 1)).mul x ((ring (m + 1 + 1)).mul j (Frobenius.pw (ring (m + 1 + 1)) x (m + 1)))
      = (ring (m + 1 + 1)).mul j ((ring (m + 1 + 1)).mul (Frobenius.pw (ring (m + 1 + 1)) x (m + 1)) x)
    lib_ring
  rw [sumK_ext (ring (m + 1 + 1)) _ _ hx, ← mul_sumK, PowerSum.power_sum_top (m + 1) hpr]
  lib_ring

include hpr in
/-- **The weighted symbol exponent**: Σ_x k_x·(−1 − x) = j. With x = c, −1 − c ≡ ℓ − 1 − c = v_(P_c)(A),
  this says Π_c (q/P_c)^(v_(P_c)(A)) = (q/P_1). -/
theorem sym_exp (j : Zp (m + 1 + 1)) (k : Zp (m + 1 + 1) → Zp (m + 1 + 1))
    (hk : ∀ x, x ≠ (ring (m + 1 + 1)).zero → (ring (m + 1 + 1)).mul x (k x) = j)
    (hk0 : k (ring (m + 1 + 1)).zero = (ring (m + 1 + 1)).zero) :
    sumK (ring (m + 1 + 1))
      (fun x => (ring (m + 1 + 1)).mul (k x)
        ((ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one) ((ring (m + 1 + 1)).neg x)))
      (CMInert.allZ (m + 1 + 1) (m + 1 + 1 + 1)) = j := by
  have hs : ∀ x, (ring (m + 1 + 1)).mul (k x)
      ((ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one) ((ring (m + 1 + 1)).neg x))
      = (ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (k x))
          ((ring (m + 1 + 1)).neg ((ring (m + 1 + 1)).mul x (k x))) := fun x => by lib_ring
  rw [sumK_ext (ring (m + 1 + 1)) _ _ hs, sumK_add, sumK_negZ m, sumK_negZ m,
    sum_k m hpr j k hk hk0, sum_xk m hpr j k hk hk0]
  lib_ring

/-- **The Stickelberger weight mod ℓ**: v + c + 1 = ℓ ⇒ v ≡ −1 − c. -/
theorem weight (v c : Nat) (h : v + c + 1 = m + 1 + 1 + 1) :
    mk (m + 1 + 1) v = (ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one)
      ((ring (m + 1 + 1)).neg (mk (m + 1 + 1) c)) := by
  have hadd : ∀ a b, (ring (m + 1 + 1)).add (mk (m + 1 + 1) a) (mk (m + 1 + 1) b) = mk (m + 1 + 1) (a + b) :=
    fun a b => Subtype.ext (by
      show md (m + 1 + 1) (md (m + 1 + 1) a + md (m + 1 + 1) b) = md (m + 1 + 1) (a + b)
      rw [← md_add2])
  have h0 : (ring (m + 1 + 1)).add (mk (m + 1 + 1) v)
      ((ring (m + 1 + 1)).add (mk (m + 1 + 1) c) (ring (m + 1 + 1)).one) = (ring (m + 1 + 1)).zero := by
    show (ring (m + 1 + 1)).add (mk (m + 1 + 1) v) ((ring (m + 1 + 1)).add (mk (m + 1 + 1) c) (mk (m + 1 + 1) 1))
      = mk (m + 1 + 1) 0
    rw [hadd c 1, hadd v (c + 1), ← Nat.add_assoc, h]
    exact Subtype.ext (by show md (m + 1 + 1) (m + 1 + 1 + 1) = md (m + 1 + 1) 0; rw [md_self]; rfl)
  calc mk (m + 1 + 1) v
      = (ring (m + 1 + 1)).add ((ring (m + 1 + 1)).add (mk (m + 1 + 1) v)
          ((ring (m + 1 + 1)).add (mk (m + 1 + 1) c) (ring (m + 1 + 1)).one))
          ((ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one)
            ((ring (m + 1 + 1)).neg (mk (m + 1 + 1) c))) := by lib_ring
    _ = _ := by rw [h0]; lib_ring

end SymProd

#print axioms SymProd.sumK_negZ
#print axioms SymProd.pw_zero_succ
#print axioms SymProd.k_form
#print axioms SymProd.sum_k
#print axioms SymProd.sum_xk
#print axioms SymProd.sym_exp
#print axioms SymProd.weight

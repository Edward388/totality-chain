/-
  ym/R2a7Exch — T45, G56e-4b5 [T1] (R2a-7h): exchanging the Boole remainder sum and the I-polynomial
  (R2a7Rem.rem_d, R2a7Poly.lk_d):
      swap    Σ_{i<m} Σ_{k<N} a(i, k) = Σ_{k<N} Σ_{i<m} a(i, k)
      exch    0 ≤ w ≤ 1, 0 ≤ q, C_k ≥ 0  ⇒
              Σ_{i<m} w^i q^{i²}·Σ_{k<N} i^k·C_k ≤ Σ_{k<N} C_k·M_k,   M_k = Σ_{i<m} i^k·q^{i²}
  Lean 4 core only, no axioms.
-/
import ym.R2a7Rem
import ym.GaussMom
import ym.R2a7Gm

namespace R2a7Exch

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_zero : ∀ n, sumN K (fun _ => K.zero) n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (sumN K (fun _ => K.zero) n) K.zero = K.zero
    rw [sum_zero n]
    lib_ring

theorem swap (a : Nat → Nat → R) (N : Nat) :
    ∀ m, sumN K (fun i => sumN K (fun k => a i k) N) m = sumN K (fun k => sumN K (fun i => a i k) m) N
  | 0 => by
    show K.zero = sumN K (fun k => K.zero) N
    rw [sum_zero K N]
  | m + 1 => by
    show K.add (sumN K (fun i => sumN K (fun k => a i k) N) m) (sumN K (fun k => a m k) N)
      = sumN K (fun k => K.add (sumN K (fun i => a i k) m) (a m k)) N
    rw [swap a N m]
    exact (sumN_add K (fun k => sumN K (fun i => a i k) m) (fun k => a m k) N).symm

theorem exch (h1 : O.le K.zero K.one) (w q : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hq0 : O.le K.zero q)
    (C : Nat → R) (hC : ∀ k, O.le K.zero (C k)) (N m : Nat) :
    O.le (sumN K (fun i => K.mul (R2a7Rem.wt K w q i) (sumN K (fun k => K.mul (pwR K (cN K i) k) (C k)) N)) m)
      (sumN K (fun k => K.mul (C k) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K q (i * i))) m)) N) := by
  have t1 : O.le (sumN K (fun i => K.mul (R2a7Rem.wt K w q i) (sumN K (fun k => K.mul (pwR K (cN K i) k) (C k)) N)) m)
      (sumN K (fun i => K.mul (pwR K q (i * i)) (sumN K (fun k => K.mul (pwR K (cN K i) k) (C k)) N)) m) :=
    GaussMom.sum_le_lt K O _ _ m (fun i _ => by
      have Snn : O.le K.zero (sumN K (fun k => K.mul (pwR K (cN K i) k) (C k)) N) :=
        R2a7Gm.sum_nn K O _ (fun k => O.mul_nonneg _ _ (AreaLower.pw_nn K O _ (BDom.cnn K O h1 i) h1 k) (hC k)) N
      have wi : O.le (pwR K w i) K.one :=
        O.le_trans _ _ _ (GaussMom.pw_le K O h1 w K.one hw0 hw1 i) (N0Close.le_eq K O _ _ (LinkIntegral.pw_one' K i))
      have qn := AreaLower.pw_nn K O q hq0 h1 (i * i)
      have t := O.mul_le_mul_right _ _ _ wi qn
      have t2 : O.le (R2a7Rem.wt K w q i) (pwR K q (i * i)) :=
        O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by generalize pwR K q (i * i) = Q; lib_ring))
      exact O.mul_le_mul_right _ _ _ t2 Snn)
  refine O.le_trans _ _ _ t1 (N0Close.le_eq K O _ _ ?_)
  have e1 : ∀ i, K.mul (pwR K q (i * i)) (sumN K (fun k => K.mul (pwR K (cN K i) k) (C k)) N)
      = sumN K (fun k => K.mul (C k) (K.mul (pwR K (cN K i) k) (pwR K q (i * i)))) N := fun i =>
    (sumN_mul K (pwR K q (i * i)) (fun k => K.mul (pwR K (cN K i) k) (C k)) N).symm.trans
      (sumN_ext K _ _ (fun k => by
        show K.mul (pwR K q (i * i)) (K.mul (pwR K (cN K i) k) (C k))
          = K.mul (C k) (K.mul (pwR K (cN K i) k) (pwR K q (i * i)))
        generalize pwR K q (i * i) = Q
        generalize pwR K (cN K i) k = P
        generalize C k = c
        lib_ring) N)
  rw [sumN_ext K _ _ e1 m]
  refine (swap K (fun i k => K.mul (C k) (K.mul (pwR K (cN K i) k) (pwR K q (i * i)))) N m).trans ?_
  exact sumN_ext K _ _ (fun k => sumN_mul K (C k) (fun i => K.mul (pwR K (cN K i) k) (pwR K q (i * i))) m) N

end R2a7Exch

#print axioms R2a7Exch.sum_zero
#print axioms R2a7Exch.swap
#print axioms R2a7Exch.exch

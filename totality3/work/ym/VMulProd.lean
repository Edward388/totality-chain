/-
  ym/VMulProd — T45, MK-dec: bond moving commutes with multiplication by 1 + t·chi_1.
    chi_pair   sum_k (chi_1 x)_k b_k = sum_k x_k (chi_1 b)_k with the boundary terms
    cgc_chi    (chi_1 a)·b = chi_1 (a·b), at every level n
    cgc_mul    ((1 + t·chi_1) a)·b = (1 + t·chi_1)(a·b)
    prod_mul   the product list of mulT t X is mulT t (mulT t (X·X)), as lists
    prod_pow   the product list of (1 + t·chi_1)^N X is (1 + t·chi_1)^(2N) (X·X), as lists
  Two bond-moving products therefore send (1 + t·chi_1)^N X to (1 + t·chi_1)^(4N) X⁴ exactly.
  Lean 4 core only, no axioms.
-/
import ym.VGoodMul

namespace VMulProd

open YMChain SU2Char HeatPair MigdalCone LinkIntegral VGoodPair VGoodMul QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem yv_chi (X : List R) : ∀ n, yv K X n = L1Full.chi1f K (co K X) n
  | 0 => rfl
  | _ + 1 => rfl

theorem chi_congr (f g : Nat → R) (h : ∀ n, f n = g n) : ∀ n, L1Full.chi1f K f n = L1Full.chi1f K g n
  | 0 => h 1
  | n + 1 => by show K.add (f n) (f (n + 2)) = K.add (g n) (g (n + 2)); rw [h n, h (n + 2)]

/-- summation by parts for chi_1 -/
theorem chi_pair (x b : Nat → R) : ∀ n,
    K.add (sumN K (fun k => K.mul (L1Full.chi1f K x k) (b k)) (n + 1)) (K.mul (x n) (b (n + 1)))
      = K.add (sumN K (fun k => K.mul (x k) (L1Full.chi1f K b k)) (n + 1)) (K.mul (x (n + 1)) (b n))
  | 0 => by
    show K.add (K.add K.zero (K.mul (x 1) (b 0))) (K.mul (x 0) (b 1)) = K.add (K.add K.zero (K.mul (x 0) (b 1))) (K.mul (x 1) (b 0))
    lib_ring
  | n + 1 => by
    have ih := chi_pair x b n
    show K.add (K.add (sumN K (fun k => K.mul (L1Full.chi1f K x k) (b k)) (n + 1)) (K.mul (K.add (x n) (x (n + 2))) (b (n + 1))))
        (K.mul (x (n + 1)) (b (n + 2)))
      = K.add (K.add (sumN K (fun k => K.mul (x k) (L1Full.chi1f K b k)) (n + 1)) (K.mul (x (n + 1)) (K.add (b n) (b (n + 2)))))
        (K.mul (x (n + 2)) (b (n + 1)))
    generalize sumN K (fun k => K.mul (L1Full.chi1f K x k) (b k)) (n + 1) = S at ih ⊢
    generalize sumN K (fun k => K.mul (x k) (L1Full.chi1f K b k)) (n + 1) = T at ih ⊢
    have e1 : K.add (K.add S (K.mul (K.add (x n) (x (n + 2))) (b (n + 1)))) (K.mul (x (n + 1)) (b (n + 2)))
        = K.add (K.add S (K.mul (x n) (b (n + 1)))) (K.add (K.mul (x (n + 2)) (b (n + 1))) (K.mul (x (n + 1)) (b (n + 2)))) := by lib_ring
    rw [e1, ih]
    lib_ring

theorem Psi_zero (b : List R) (k : Nat) : CgWindow.Psi K b k 0 = co K b k := by
  have h := CgWindow.Psi_hi K b 0 k
  rw [Nat.zero_add] at h
  rw [h]
  show K.add K.zero (co K b k) = _
  lib_ring

theorem Psi_one (b : List R) : ∀ j, CgWindow.Psi K b j 1 = L1Full.chi1f K (co K b) j
  | 0 => by
    have h := CgWindow.Psi_lo K b 0 1
    rw [show (0 : Nat) + 1 = 1 from rfl] at h
    rw [h]
    show K.add K.zero (co K b 1) = co K b 1
    lib_ring
  | i + 1 => by
    have h := CgWindow.Psi_hi K b 1 i
    rw [Nat.add_comm 1 i] at h
    rw [h]
    show K.add (K.add K.zero (co K b i)) (co K b (i + 2)) = K.add (co K b i) (co K b (i + 2))
    lib_ring

/-- **(chi_1 a)·b = chi_1 (a·b)** at every level -/
theorem cgc_chi (a b : List R) (M : Nat) (ha : a.length = M + 1) (n : Nat) :
    sumN K (fun k => K.mul (L1Full.chi1f K (co K a) k) (CgWindow.Psi K b k n)) (M + 2) = L1Full.chi1f K (cgc K a b) n := by
  have z1 : co K a (M + 1) = K.zero := HeatLR.co_out K a _ (by rw [ha]; exact Nat.le_refl _)
  have z2 : co K a (M + 2) = K.zero := HeatLR.co_out K a _ (by rw [ha]; exact Nat.le_succ _)
  cases n with
  | zero =>
    show _ = cgc K a b 1
    rw [OneStep.cgc_sum K a b M 1 ha,
      sumN_ext K _ (fun k => K.mul (L1Full.chi1f K (co K a) k) (co K b k)) (fun k => by rw [Psi_zero]) (M + 2),
      sumN_ext K (fun j => K.mul (co K a j) (CgWindow.Psi K b j 1)) (fun k => K.mul (co K a k) (L1Full.chi1f K (co K b) k))
        (fun k => by rw [Psi_one]) (M + 1)]
    have h := chi_pair K (co K a) (co K b) (M + 1)
    rw [show M + 1 + 1 = M + 2 from rfl, z1, z2] at h
    have e : sumN K (fun k => K.mul (co K a k) (L1Full.chi1f K (co K b) k)) (M + 2)
        = K.add (sumN K (fun k => K.mul (co K a k) (L1Full.chi1f K (co K b) k)) (M + 1))
          (K.mul (co K a (M + 1)) (L1Full.chi1f K (co K b) (M + 1))) := rfl
    rw [e, z1] at h
    generalize sumN K (fun k => K.mul (L1Full.chi1f K (co K a) k) (co K b k)) (M + 2) = S at h ⊢
    generalize sumN K (fun k => K.mul (co K a k) (L1Full.chi1f K (co K b) k)) (M + 1) = T at h ⊢
    have l : S = K.add S (K.mul K.zero (co K b (M + 2))) := by lib_ring
    exact l.trans (h.trans (by lib_ring))
  | succ m =>
    rw [L1Full.chi1_sum K b (co K a) M m z1 z2]
    show _ = K.add (cgc K a b m) (cgc K a b (m + 2))
    rw [OneStep.cgc_sum K a b M m ha, OneStep.cgc_sum K a b M (m + 2) ha,
      sumN_ext K _ (fun j => K.add (K.mul (co K a j) (CgWindow.Psi K b j m)) (K.mul (co K a j) (CgWindow.Psi K b j (m + 2))))
        (fun j => by lib_ring) (M + 1), sumN_add]

/-- **((1 + t·chi_1) a)·b = (1 + t·chi_1)(a·b)** -/
theorem cgc_mul (t : R) (a b : List R) (M : Nat) (ha : a.length = M + 1) (n : Nat) :
    cgc K (mulT K t a) b n = K.add (cgc K a b n) (K.mul t (L1Full.chi1f K (cgc K a b) n)) := by
  have z1 : co K a (M + 1) = K.zero := HeatLR.co_out K a _ (by rw [ha]; exact Nat.le_refl _)
  rw [OneStep.cgc_sum K (mulT K t a) b (M + 1) n (by rw [len_mulT, ha]), ← cgc_chi K a b M ha n]
  rw [sumN_ext K _ (fun j => K.add (K.mul (co K a j) (CgWindow.Psi K b j n))
      (K.mul t (K.mul (L1Full.chi1f K (co K a) j) (CgWindow.Psi K b j n))))
      (fun j => by rw [co_mulT]; unfold mc; rw [yv_chi]; lib_ring) (M + 1 + 1), sumN_add, sumN_mul]
  have e : sumN K (fun j => K.mul (co K a j) (CgWindow.Psi K b j n)) (M + 1 + 1)
      = K.add (sumN K (fun j => K.mul (co K a j) (CgWindow.Psi K b j n)) (M + 1)) (K.mul (co K a (M + 1)) (CgWindow.Psi K b (M + 1) n)) := rfl
  rw [e, z1, OneStep.cgc_sum K a b M n ha, show M + 1 + 1 = M + 2 from rfl]
  lib_ring

theorem list_ext : ∀ (a b : List R), a.length = b.length → (∀ j, co K a j = co K b j) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: a, y :: b, h, e => by
    have e0 : x = y := e 0
    rw [e0, list_ext a b (Nat.succ.inj h) (fun j => e (j + 1))]

/-- **the product list of (1 + t·chi_1) X is (1 + t·chi_1)² (X·X)** -/
theorem prod_mul (t : R) (X : List R) (M : Nat) (hX : X.length = M + 2) :
    L1Full.prodL K (mulT K t X) (M + 1) = mulT K t (mulT K t (L1Full.prodL K X M)) := by
  apply list_ext K
  · rw [HeatSecondStep.len_prodL, len_mulT, len_mulT, HeatSecondStep.len_prodL]
    show 2 * (M + 1) + 3 = 2 * M + 3 + 1 + 1
    lib_nat
  · intro j
    rw [L1Full.co_prodL K (mulT K t X) (M + 1) (by rw [len_mulT, hX]) j, cgc_mul K t X (mulT K t X) (M + 1) hX j, co_mulT]
    have c1 : ∀ n, cgc K X (mulT K t X) n = co K (mulT K t (L1Full.prodL K X M)) n := fun n => by
      rw [L1Full.cgc_comm, cgc_mul K t X X (M + 1) hX n, co_mulT]
      unfold mc
      rw [yv_chi, L1Full.co_prodL K X M hX, chi_congr K (co K (L1Full.prodL K X M)) (cgc K X X) (L1Full.co_prodL K X M hX) n]
    unfold mc
    rw [yv_chi, c1 j, chi_congr K _ _ c1 j]

/-- **the product list of (1 + t·chi_1)^N X is (1 + t·chi_1)^(2N) (X·X)** -/
theorem prod_pow (t : R) (X : List R) (M : Nat) (hX : X.length = M + 2) :
    ∀ N, L1Full.prodL K (powT K t X N) (M + N) = powT K t (L1Full.prodL K X M) (2 * N)
  | 0 => rfl
  | N + 1 => by
    have h := prod_mul K t (powT K t X N) (M + N) (by rw [len_powT, hX]; lib_nat)
    rw [prod_pow t X M hX N] at h
    exact h

end VMulProd

#print axioms VMulProd.chi_pair
#print axioms VMulProd.Psi_zero
#print axioms VMulProd.Psi_one
#print axioms VMulProd.cgc_chi
#print axioms VMulProd.cgc_mul
#print axioms VMulProd.list_ext
#print axioms VMulProd.prod_mul
#print axioms VMulProd.prod_pow

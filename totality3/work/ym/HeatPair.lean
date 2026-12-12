/-
  ym/HeatPair — T45, G44d (heat pair weight by completing the square): with q = Q², m = j+1, l = k+1, M = m+l, d = |m−l|,
    d² Q^{M²+d²} + 4 · H_j H_k q² = M² Q^{M²+d²},   H_j = (j+1) q^{j(j+2)},
  i.e. H_j H_k = q^{−2} (M² − d²)/4 · Q^{M²+d²}: the pair weight depends on (M, d) through a Gaussian in each.
  Lean 4 core only, no axioms.
-/
import ym.CgSplit
import ym.HeatDec

namespace HeatPair

open YMChain LinkIntegral SU2Char CgSplit

variable {R : Type} (K : DetChain.CRing R)

theorem heat_pair (Q : R) (j k : Nat) :
    K.add (K.mul (cN K (dist j k * dist j k)) (pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k)))
      (K.mul (cN K 4) (K.mul (K.mul (K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2))))
        (K.mul (cN K (k + 1)) (pwR K (K.mul Q Q) (k * (k + 2))))) (pwR K (K.mul Q Q) 2)))
    = K.mul (cN K ((j + k + 2) * (j + k + 2))) (pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k)) := by
  have e1 : K.mul (K.mul (K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2))))
        (K.mul (cN K (k + 1)) (pwR K (K.mul Q Q) (k * (k + 2))))) (pwR K (K.mul Q Q) 2)
      = K.mul (K.mul (cN K (j + 1)) (cN K (k + 1))) (pwR K (K.mul Q Q) (j * (j + 2) + k * (k + 2) + 2)) := by
    rw [GKS.pwR_add, GKS.pwR_add]; lib_ring
  have e2 : pwR K (K.mul Q Q) (j * (j + 2) + k * (k + 2) + 2)
      = pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k) := by
    rw [HeatDec.pw_mul_pw, ← GKS.pwR_add]
    congr 1
    have s := sq_sum (j + 1) (k + 1)
    have d : dist (j + 1) (k + 1) = dist j k := rfl
    rw [d, show j + 1 + (k + 1) = j + k + 2 by lib_nat] at s
    rw [← s]; lib_nat
  have e3 : cN K ((j + k + 2) * (j + k + 2)) = K.add (cN K (dist j k * dist j k)) (K.mul (cN K 4) (K.mul (cN K (j + 1)) (cN K (k + 1)))) := by
    have s := sq_split (j + 1) (k + 1)
    have d : dist (j + 1) (k + 1) = dist j k := rfl
    rw [d, show j + 1 + (k + 1) = j + k + 2 by lib_nat] at s
    rw [s, cN_add, SU2CharExp.cN_mul K 4, SU2CharExp.cN_mul K (j + 1)]
  rw [e1, e2, e3]
  generalize pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k) = X
  lib_ring

/-- shifting the start index of a weighted sum -/
theorem dot_off (f : Nat → R) : ∀ m p, dot K m p f = dot K 0 p (fun k => f (m + k))
  | 0, p => dot_ext K f _ (fun k => by rw [Nat.zero_add]) 0 p
  | m + 1, p => by
    rw [Fusion.dot_succ, dot_off (fun i => f (i + 1)) m p]
    exact dot_ext K _ _ (fun k => by show f (m + k + 1) = f (m + 1 + k); rw [show m + k + 1 = m + 1 + k by lib_nat]) 0 p

/-- **U(1) part is a Cauchy product**: Σ_{j,k} A_j B_k g(j+k) = Σ_T (A⋆B)_T g(T) -/
theorem dot_cauchy (g : Nat → R) (a b : List R) :
    dot K 0 a (fun j => dot K 0 b (fun k => g (j + k))) = dot K 0 (mulL K a b) g := by
  rw [dot_mulL]
  exact dot_ext K _ _ (fun j => (dot_off K g j b).symm) 0 a

/-- correlation sum Σ_{j,k} A_j B_k g(|j−k|) -/
def corrS (a b : List R) (g : Nat → R) : R := dot K 0 a (fun j => dot K 0 b (fun k => g (dist j k)))

/-- **recursion for the |j−k| part** (peeling the first entries) -/
theorem corrS_cons (x y : R) (a b : List R) (g : Nat → R) :
    corrS K (x :: a) (y :: b) g = K.add (K.add (K.add (K.mul (K.mul x y) (g 0)) (K.mul x (dot K 1 b g)))
      (K.mul y (dot K 1 a g))) (corrS K a b g) := by
  show K.add (K.mul x (K.add (K.mul y (g 0)) (dot K 1 b (fun k => g (dist 0 k)))))
      (dot K 1 a (fun j => dot K 0 (y :: b) (fun k => g (dist j k)))) = _
  rw [dot_off K _ 1 a]
  have e : ∀ j, dot K 0 (y :: b) (fun k => g (dist (1 + j) k))
      = K.add (K.mul y (g (1 + j))) (dot K 0 b (fun k => g (dist j k))) := by
    intro j
    rw [show 1 + j = j + 1 by lib_nat]
    show K.add (K.mul y (g (j + 1))) (dot K 1 b (fun k => g (dist (j + 1) k))) = _
    rw [dot_off K _ 1 b]
    congr 1
    exact dot_ext K _ _ (fun k => by rw [show 1 + k = k + 1 by lib_nat]; rfl) 0 b
  rw [dot_ext K _ _ e 0 a, dot_fadd, dot_ext K (fun j => K.mul y (g (1 + j))) (fun j => K.mul y (g (1 + j))) (fun _ => rfl),
    dot_fsmul, ← dot_off K g 1 a]
  show K.add (K.mul x (K.add (K.mul y (g 0)) (dot K 1 b g))) (K.add (K.mul y (dot K 1 a g)) (corrS K a b g)) = _
  generalize dot K 1 b g = B1; generalize dot K 1 a g = A1; generalize corrS K a b g = C
  lib_ring

/-- antidiagonal sum Σ_{j+k=T} f j k -/
def anti (f : Nat → Nat → R) : Nat → R
  | 0 => f 0 0
  | T + 1 => K.add (f 0 (T + 1)) (anti (fun j k => f (j + 1) k) T)

theorem anti_ext (f g : Nat → Nat → R) (h : ∀ j k, f j k = g j k) : ∀ T, anti K f T = anti K g T
  | 0 => h 0 0
  | T + 1 => by
    show K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T) = K.add (g 0 (T + 1)) (anti K (fun j k => g (j + 1) k) T)
    rw [h 0 (T + 1), anti_ext (fun j k => f (j + 1) k) (fun j k => g (j + 1) k) (fun j k => h (j + 1) k) T]

theorem anti_add (f g : Nat → Nat → R) : ∀ T, anti K (fun j k => K.add (f j k) (g j k)) T = K.add (anti K f T) (anti K g T)
  | 0 => rfl
  | T + 1 => by
    show K.add (K.add (f 0 (T + 1)) (g 0 (T + 1))) (anti K (fun j k => K.add (f (j + 1) k) (g (j + 1) k)) T)
      = K.add (K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T)) (K.add (g 0 (T + 1)) (anti K (fun j k => g (j + 1) k) T))
    rw [anti_add (fun j k => f (j + 1) k) (fun j k => g (j + 1) k) T]
    generalize anti K (fun j k => f (j + 1) k) T = A; generalize anti K (fun j k => g (j + 1) k) T = B
    lib_ring

/-- a factor depending only on j + k comes out of the antidiagonal sum -/
theorem anti_diag (c : Nat → R) (f : Nat → Nat → R) : ∀ T, anti K (fun j k => K.mul (c (j + k)) (f j k)) T = K.mul (c T) (anti K f T)
  | 0 => rfl
  | T + 1 => by
    show K.add (K.mul (c (0 + (T + 1))) (f 0 (T + 1))) (anti K (fun j k => K.mul (c (j + 1 + k)) (f (j + 1) k)) T)
      = K.mul (c (T + 1)) (K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T))
    rw [anti_ext K (fun j k => K.mul (c (j + 1 + k)) (f (j + 1) k)) (fun j k => K.mul (c (j + k + 1)) (f (j + 1) k))
      (fun j k => by rw [show j + 1 + k = j + k + 1 by lib_nat]) T,
      anti_diag (fun t => c (t + 1)) (fun j k => f (j + 1) k) T, Nat.zero_add]
    generalize anti K (fun j k => f (j + 1) k) T = A
    lib_ring

/-- **heat Cauchy coefficient, closed form**: with M = T+2, d = |j−k|,
    4 q² Σ_{j+k=T} H_j H_k + Q^{M²} Σ d² Q^{d²} = M² Q^{M²} Σ Q^{d²} -/
theorem heat_anti (Q : R) (T : Nat) :
    K.add (anti K (fun j k => K.mul (cN K 4) (K.mul (K.mul (K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2))))
        (K.mul (cN K (k + 1)) (pwR K (K.mul Q Q) (k * (k + 2))))) (pwR K (K.mul Q Q) 2))) T)
      (K.mul (pwR K Q ((T + 2) * (T + 2))) (anti K (fun j k => K.mul (cN K (dist j k * dist j k)) (pwR K Q (dist j k * dist j k))) T))
    = K.mul (K.mul (cN K ((T + 2) * (T + 2))) (pwR K Q ((T + 2) * (T + 2))))
        (anti K (fun j k => pwR K Q (dist j k * dist j k)) T) := by
  have hp : ∀ j k, K.add (K.mul (pwR K Q ((j + k + 2) * (j + k + 2)))
        (K.mul (cN K (dist j k * dist j k)) (pwR K Q (dist j k * dist j k))))
      (K.mul (cN K 4) (K.mul (K.mul (K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2))))
        (K.mul (cN K (k + 1)) (pwR K (K.mul Q Q) (k * (k + 2))))) (pwR K (K.mul Q Q) 2)))
      = K.mul (K.mul (cN K ((j + k + 2) * (j + k + 2))) (pwR K Q ((j + k + 2) * (j + k + 2)))) (pwR K Q (dist j k * dist j k)) := by
    intro j k
    have e := heat_pair K Q j k
    rw [GKS.pwR_add] at e
    generalize pwR K Q ((j + k + 2) * (j + k + 2)) = A at e ⊢
    generalize pwR K Q (dist j k * dist j k) = B at e ⊢
    generalize cN K (dist j k * dist j k) = D at e ⊢
    generalize cN K ((j + k + 2) * (j + k + 2)) = C at e ⊢
    rw [show K.mul A (K.mul D B) = K.mul D (K.mul A B) by lib_ring, show K.mul (K.mul C A) B = K.mul C (K.mul A B) by lib_ring]
    exact e
  have h2 := anti_ext K _ _ hp T
  rw [anti_add, anti_diag K (fun t => pwR K Q ((t + 2) * (t + 2))),
    anti_diag K (fun t => K.mul (cN K ((t + 2) * (t + 2))) (pwR K Q ((t + 2) * (t + 2))))] at h2
  rw [← h2, K.add_comm]

/-- coefficient of a list, zero past its end -/
def co : List R → Nat → R
  | [], _ => K.zero
  | x :: _, 0 => x
  | _ :: p, n + 1 => co p n

theorem co_addL : ∀ (p q : List R) n, co K (SU2Haar.addL K p q) n = K.add (co K p n) (co K q n)
  | [], q, n => by show co K q n = K.add K.zero (co K q n); rw [K.zero_add]
  | a :: p, [], n => by show co K (a :: p) n = K.add (co K (a :: p) n) K.zero; rw [DetChain.add_zero']
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, n + 1 => co_addL p q n

theorem co_smulL (c : R) : ∀ (p : List R) n, co K (SU2Haar.smulL K c p) n = K.mul c (co K p n)
  | [], n => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | a :: p, 0 => rfl
  | a :: p, n + 1 => co_smulL c p n

theorem anti_zero : ∀ (f : Nat → Nat → R), (∀ j k, f j k = K.zero) → ∀ T, anti K f T = K.zero
  | f, h, 0 => h 0 0
  | f, h, T + 1 => by
    show K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T) = K.zero
    rw [h 0 (T + 1), anti_zero (fun j k => f (j + 1) k) (fun j k => h (j + 1) k) T, K.zero_add]

/-- **Cauchy-product coefficients are antidiagonal sums** -/
theorem co_mulL : ∀ (a b : List R) T, co K (mulL K a b) T = anti K (fun j k => K.mul (co K a j) (co K b k)) T
  | [], b, T => (anti_zero K _ (fun j k => by show K.mul K.zero (co K b k) = K.zero; rw [K.mul_comm, DetChain.mul_zero]) T).symm
  | x :: a, b, 0 => by
    show co K (SU2Haar.addL K (SU2Haar.smulL K x b) (K.zero :: mulL K a b)) 0 = K.mul x (co K b 0)
    rw [co_addL, co_smulL]; show K.add (K.mul x (co K b 0)) K.zero = _; rw [DetChain.add_zero']
  | x :: a, b, T + 1 => by
    show co K (SU2Haar.addL K (SU2Haar.smulL K x b) (K.zero :: mulL K a b)) (T + 1)
      = K.add (K.mul x (co K b (T + 1))) (anti K (fun j k => K.mul (co K a j) (co K b k)) T)
    rw [co_addL, co_smulL]
    show K.add (K.mul x (co K b (T + 1))) (co K (mulL K a b) T) = _
    rw [co_mulL a b T]

/-- picking a coefficient with a Kronecker delta -/
theorem dot_dl : ∀ (b : List R) j, dot K 0 b (fun k => cN K (SU2Haar.dl j k)) = co K b j
  | [], _ => rfl
  | x :: b, 0 => by
    show K.add (K.mul x (cN K 1)) (dot K 1 b (fun k => cN K (SU2Haar.dl 0 k))) = x
    rw [dot_off K _ 1 b, dot_ext K _ (fun _ => K.zero) (fun k => by rw [show 1 + k = k + 1 by lib_nat]; rfl) 0 b,
      dot_fzero, DetChain.add_zero']
    rw [SU2CharExp.cN_one, K.mul_comm, K.one_mul]
  | x :: b, j + 1 => by
    show K.add (K.mul x (cN K 0)) (dot K 1 b (fun k => cN K (SU2Haar.dl (j + 1) k))) = co K b j
    rw [dot_off K _ 1 b, dot_ext K _ (fun k => cN K (SU2Haar.dl j k)) (fun k => by rw [show 1 + k = k + 1 by lib_nat]; rfl) 0 b,
      dot_dl b j]
    show K.add (K.mul x K.zero) (co K b j) = co K b j
    rw [DetChain.mul_zero, K.zero_add]

/-- **c₀(A·B) = Σ A_j B_j** -/
theorem cgc_zero (a b : List R) : MigdalCone.cgc K a b 0 = dot K 0 a (fun j => co K b j) := by
  show dot K 0 a (fun j => dot K 0 b (fun k => cN K (Fusion.cg j k 0))) = _
  exact dot_ext K _ _ (fun j => by rw [dot_ext K _ _ (fun k => by rw [cg_zero]) 0 b, dot_dl]) 0 a

/-- **c₁(A·B) = Σ A_j (B_{j+1} + B_{j−1})** -/
theorem cgc_one (a b : List R) : MigdalCone.cgc K a b 1 = dot K 0 a (fun j => K.add (co K b (j + 1)) (co K (K.zero :: b) j)) := by
  show dot K 0 a (fun j => dot K 0 b (fun k => cN K (Fusion.cg j k 1))) = _
  apply dot_ext
  intro j
  rw [dot_ext K _ _ (fun k => by rw [cg_one, cN_add]) 0 b, dot_fadd]
  congr 1
  · rw [dot_ext K _ _ (fun k => by rw [SU2Haar.dl_symm]) 0 b, dot_dl]
  · rw [← dot_dl K (K.zero :: b) j]
    show _ = K.add (K.mul K.zero (cN K (SU2Haar.dl j 0))) (dot K 1 b (fun k => cN K (SU2Haar.dl j k)))
    rw [dot_off K _ 1 b, K.mul_comm, DetChain.mul_zero, K.zero_add]
    exact dot_ext K _ _ (fun k => by rw [SU2Haar.dl_symm, show 1 + k = k + 1 by lib_nat]) 0 b

end HeatPair

#print axioms HeatPair.heat_pair
#print axioms HeatPair.dot_off
#print axioms HeatPair.dot_cauchy
#print axioms HeatPair.corrS_cons
#print axioms HeatPair.anti_diag
#print axioms HeatPair.heat_anti
#print axioms HeatPair.co_mulL
#print axioms HeatPair.cgc_zero
#print axioms HeatPair.cgc_one

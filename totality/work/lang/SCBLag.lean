/-
  lang/SCBLag — SC_MAP step S11-B5b (the string projectors of lang/SCBInv as Lagrange polynomials). Over a
  commutative ring, let X be a pointwise linear operator on vectors Nat → R (Lin1) and let v = Σ_(t<T) w_t with
  X w_t = λ_t w_t (an eigen-decomposition; for X = Λ L the eigenvalues are lang/SCLamEig's f(j)). The Lagrange
  operator P_l = Π_(s ∈ l) (X − λ_s) (prodOp) acts on an eigenvector by the scalar Π_(s ∈ l) (λ_t − λ_s)
  (eig_prod), and on v by Σ_t Π_(s ∈ l)(λ_t − λ_s) w_t (prod_sum); when l contains every index t ≠ t₀ below T,
  only t₀ survives (prodS_zero, sum_kron), so for d with d Π_(s ∈ l)(λ_(t₀) − λ_s) = 1
      d · P_l v = w_(t₀)                                                                         (lag_proj)
  and d · P_l is algebraic when X is, through lang/SCBInv's closure of algebraic operators under sums, scalars
  and composition over LibSum.toSemi K (alg_proj). These are the projectors π_t of lang/SCBInv.lefB_of_proj.
    Lin1, fac, prodOp, prodS, sumV, sumR, X_zero, prod_resp, prod_add, prod_zero, eig_prod, prod_sum, sumR_zero,
    lt_of_le_ne, sum_kron, prodS_zero, lag_proj, alg_fac, alg_prodOp, alg_proj
  Lean 4 core plus lang/SCBInv; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBInv
import lib.RingTac

namespace SCBLag

open DetChain LibRing LibSum SCBDef SCBInv

section
variable {R : Type} (K : CRing R)

/-- X is additive, homogeneous and respects pointwise equality, at every coordinate. -/
def Lin1 (X : (Nat → R) → Nat → R) : Prop :=
  (∀ (v w : Nat → R) k, X (fun j => K.add (v j) (w j)) k = K.add (X v k) (X w k)) ∧
  (∀ (c : R) (v : Nat → R) k, X (fun j => K.mul c (v j)) k = K.mul c (X v k)) ∧
  (∀ v w : Nat → R, (∀ j, v j = w j) → ∀ k, X v k = X w k)

/-- X − a. -/
def fac (X : (Nat → R) → Nat → R) (a : R) : (Nat → R) → Nat → R := fun v k => K.add (X v k) (K.mul (K.neg a) (v k))

/-- Π_(s ∈ l) (X − λ_s). -/
def prodOp (X : (Nat → R) → Nat → R) (lam : Nat → R) : List Nat → (Nat → R) → Nat → R
  | [] => fun v => v
  | s :: l => fun v => fac K X (lam s) (prodOp X lam l v)

/-- Π_(s ∈ l) (μ − λ_s). -/
def prodS (μ : R) (lam : Nat → R) : List Nat → R
  | [] => K.one
  | s :: l => K.mul (K.add μ (K.neg (lam s))) (prodS μ lam l)

/-- Σ_(t<T) w_t. -/
def sumV (w : Nat → Nat → R) : Nat → Nat → R
  | 0 => fun _ => K.zero
  | T + 1 => fun k => K.add (sumV w T k) (w T k)

/-- Σ_(t<T) f t. -/
def sumR (f : Nat → R) : Nat → R
  | 0 => K.zero
  | T + 1 => K.add (sumR f T) (f T)

variable (X : (Nat → R) → Nat → R) (lam : Nat → R)

theorem X_zero (hX : Lin1 K X) (k : Nat) : X (fun _ => K.zero) k = K.zero := by
  have e : X (fun _ => K.zero) k = X (fun _ => K.mul K.zero K.zero) k :=
    hX.2.2 _ _ (fun _ => by
      show K.zero = K.mul K.zero K.zero
      lib_ring) k
  rw [e, hX.2.1 K.zero (fun _ => K.zero) k]
  lib_ring

theorem prod_resp (hX : Lin1 K X) : ∀ (l : List Nat) (v w : Nat → R), (∀ j, v j = w j) → ∀ k, prodOp K X lam l v k = prodOp K X lam l w k
  | [], _, _, h, k => h k
  | s :: l, v, w, h, k => by
    show K.add (X (prodOp K X lam l v) k) (K.mul (K.neg (lam s)) (prodOp K X lam l v k))
      = K.add (X (prodOp K X lam l w) k) (K.mul (K.neg (lam s)) (prodOp K X lam l w k))
    rw [hX.2.2 _ _ (prod_resp hX l v w h) k, prod_resp hX l v w h k]

theorem prod_add (hX : Lin1 K X) : ∀ (l : List Nat) (v w : Nat → R) (k : Nat),
    prodOp K X lam l (fun j => K.add (v j) (w j)) k = K.add (prodOp K X lam l v k) (prodOp K X lam l w k)
  | [], _, _, _ => rfl
  | s :: l, v, w, k => by
    show K.add (X (prodOp K X lam l (fun j => K.add (v j) (w j))) k)
        (K.mul (K.neg (lam s)) (prodOp K X lam l (fun j => K.add (v j) (w j)) k))
      = K.add (K.add (X (prodOp K X lam l v) k) (K.mul (K.neg (lam s)) (prodOp K X lam l v k)))
          (K.add (X (prodOp K X lam l w) k) (K.mul (K.neg (lam s)) (prodOp K X lam l w k)))
    rw [hX.2.2 _ (fun j => K.add (prodOp K X lam l v j) (prodOp K X lam l w j)) (fun j => prod_add hX l v w j) k,
      hX.1, prod_add hX l v w k]
    lib_ring

theorem prod_zero (hX : Lin1 K X) : ∀ (l : List Nat) (k : Nat), prodOp K X lam l (fun _ => K.zero) k = K.zero
  | [], _ => rfl
  | s :: l, k => by
    show K.add (X (prodOp K X lam l (fun _ => K.zero)) k) (K.mul (K.neg (lam s)) (prodOp K X lam l (fun _ => K.zero) k))
      = K.zero
    rw [hX.2.2 _ (fun _ => K.zero) (fun j => prod_zero hX l j) k, X_zero K X hX k, prod_zero hX l k]
    lib_ring

/-- **an eigenvector is scaled by Π_(s ∈ l) (μ − λ_s).** -/
theorem eig_prod (hX : Lin1 K X) (μ : R) (w : Nat → R) (hw : ∀ j, X w j = K.mul μ (w j)) :
    ∀ (l : List Nat) (k : Nat), prodOp K X lam l w k = K.mul (prodS K μ lam l) (w k)
  | [], k => by
    show w k = K.mul K.one (w k)
    lib_ring
  | s :: l, k => by
    show K.add (X (prodOp K X lam l w) k) (K.mul (K.neg (lam s)) (prodOp K X lam l w k))
      = K.mul (K.mul (K.add μ (K.neg (lam s))) (prodS K μ lam l)) (w k)
    rw [hX.2.2 _ (fun j => K.mul (prodS K μ lam l) (w j)) (fun j => eig_prod hX μ w hw l j) k,
      hX.2.1, hw k, eig_prod hX μ w hw l k]
    lib_ring

theorem prod_sum (hX : Lin1 K X) (w : Nat → Nat → R) (hw : ∀ t j, X (w t) j = K.mul (lam t) (w t j)) (l : List Nat) :
    ∀ (T k : Nat), prodOp K X lam l (sumV K w T) k = sumR K (fun t => K.mul (prodS K (lam t) lam l) (w t k)) T
  | 0, k => prod_zero K X lam hX l k
  | T + 1, k => by
    show prodOp K X lam l (fun j => K.add (sumV K w T j) (w T j)) k
      = K.add (sumR K (fun t => K.mul (prodS K (lam t) lam l) (w t k)) T) (K.mul (prodS K (lam T) lam l) (w T k))
    rw [prod_add K X lam hX l, prod_sum hX w hw l T k, eig_prod K X lam hX (lam T) (w T) (hw T) l k]

theorem sumR_zero (f : Nat → R) : ∀ T, (∀ t, t < T → f t = K.zero) → sumR K f T = K.zero
  | 0, _ => rfl
  | T + 1, h => by
    show K.add (sumR K f T) (f T) = K.zero
    rw [sumR_zero f T (fun t ht => h t (Nat.le.step ht)), h T Nat.le.refl]
    lib_ring

theorem lt_of_le_ne (a b : Nat) (h : a ≤ b) (hne : a ≠ b) : a < b := by
  cases h with
  | refl => exact absurd rfl hne
  | step h' => exact Nat.succ_le_succ h'

theorem sum_kron (f : Nat → R) (t0 : Nat) : ∀ T, t0 < T → (∀ t, t < T → t ≠ t0 → f t = K.zero) → sumR K f T = f t0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | T + 1, h, hz => by
    show K.add (sumR K f T) (f T) = f t0
    match Nat.decEq t0 T with
    | isTrue e =>
      rw [sumR_zero K f T (fun t ht => hz t (Nat.le.step ht) (fun et => Nat.ne_of_lt ht (et.trans e))), e]
      lib_ring
    | isFalse ne =>
      have hlt : t0 < T := lt_of_le_ne t0 T (Nat.le_of_lt_succ h) ne
      rw [sum_kron f t0 T hlt (fun t ht hne => hz t (Nat.le.step ht) hne), hz T Nat.le.refl (fun e => ne e.symm)]
      lib_ring

theorem prodS_zero (t : Nat) : ∀ l : List Nat, List.Mem t l → prodS K (lam t) lam l = K.zero
  | [], h => nomatch h
  | _ :: l, List.Mem.head _ => by
    show K.mul (K.add (lam t) (K.neg (lam t))) (prodS K (lam t) lam l) = K.zero
    rw [K.add_neg]
    lib_ring
  | s :: l, List.Mem.tail _ ht => by
    show K.mul (K.add (lam t) (K.neg (lam s))) (prodS K (lam t) lam l) = K.zero
    rw [prodS_zero t l ht]
    lib_ring

/-- **the Lagrange operator d · Π_(s ∈ l) (X − λ_s) picks the component w_(t₀).** -/
theorem lag_proj (hX : Lin1 K X) (w : Nat → Nat → R) (hw : ∀ t j, X (w t) j = K.mul (lam t) (w t j)) (T t0 : Nat) (ht0 : t0 < T)
    (l : List Nat) (hl : ∀ t, t < T → t ≠ t0 → List.Mem t l) (d : R) (hd : K.mul d (prodS K (lam t0) lam l) = K.one)
    (v : Nat → R) (hv : ∀ j, v j = sumV K w T j) (k : Nat) :
    K.mul d (prodOp K X lam l v k) = w t0 k := by
  rw [prod_resp K X lam hX l v (sumV K w T) hv k, prod_sum K X lam hX w hw l T k,
    sum_kron K _ t0 T ht0 (fun t ht hne => by
      show K.mul (prodS K (lam t) lam l) (w t k) = K.zero
      rw [prodS_zero K lam t l (hl t ht hne)]
      lib_ring)]
  show K.mul d (K.mul (prodS K (lam t0) lam l) (w t0 k)) = w t0 k
  rw [← K.mul_assoc, hd]
  lib_ring

end

section
variable {R : Type} (K : CRing R)

theorem alg_fac (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C) (hD : DiagAx (toSemi K) C)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (a : R) : AlgOp (toSemi K) C (fac K X a) :=
  algOp_add (toSemi K) C hC X (fun v k => K.mul (K.neg a) (v k)) hXa
    (algOp_scal (toSemi K) C hS (K.neg a) (fun v => v) (algOp_id (toSemi K) C hD))

theorem alg_prodOp (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C) (hD : DiagAx (toSemi K) C)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (lam : Nat → R) :
    ∀ l : List Nat, AlgOp (toSemi K) C (prodOp K X lam l)
  | [] => algOp_id (toSemi K) C hD
  | s :: l => algOp_comp (toSemi K) C hC (prodOp K X lam l) (fac K X (lam s))
      (alg_prodOp C hC hS hD X hXa lam l) (alg_fac K C hC hS hD X hXa (lam s))

/-- **the Lagrange projector is algebraic when X is.** -/
theorem alg_proj (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C) (hD : DiagAx (toSemi K) C)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (lam : Nat → R) (l : List Nat) (d : R) :
    AlgOp (toSemi K) C (fun v k => K.mul d (prodOp K X lam l v k)) :=
  algOp_scal (toSemi K) C hS d (prodOp K X lam l) (alg_prodOp K C hC hS hD X hXa lam l)

end

end SCBLag

#print axioms SCBLag.Lin1
#print axioms SCBLag.fac
#print axioms SCBLag.prodOp
#print axioms SCBLag.prodS
#print axioms SCBLag.sumV
#print axioms SCBLag.sumR
#print axioms SCBLag.X_zero
#print axioms SCBLag.prod_resp
#print axioms SCBLag.prod_add
#print axioms SCBLag.prod_zero
#print axioms SCBLag.eig_prod
#print axioms SCBLag.prod_sum
#print axioms SCBLag.sumR_zero
#print axioms SCBLag.lt_of_le_ne
#print axioms SCBLag.sum_kron
#print axioms SCBLag.prodS_zero
#print axioms SCBLag.lag_proj
#print axioms SCBLag.alg_fac
#print axioms SCBLag.alg_prodOp
#print axioms SCBLag.alg_proj

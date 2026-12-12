/-
  ym/ProdBridgeE — T45C-g1 step 38 (Wilson weight, part 6): the plaquette product weight of ym/GapHE (the masked
  product prodC of the weights 1 + f_i over the full mask) is the product Π_p E_N(β w_p) of ym/ExpProdE.
    allT n             the full mask of length n
    prodRf_split       Π_{j<n+1} f j = f 0 · Π_{j<n} f (j + 1)
    ev_prodC_all       ev(prodC g k (allT n)) = Π_{j<n} ev(g (k + j))
    ev_sumC            ev(Σ_{k<n} a_k w^k) = Σ_{k<n} a_k (ev w)^k
    aT                 a_0 = 0, a_k = c_k β^k (k ≥ 1): the coefficients of E_N(β w) − 1
    ev_trunc           1 + Σ_{k≤N} a_k w^k = E_N(β w) (c_0 = 1)
    ev_full            ev of the full-mask product of the weights 1 + Σ_{k≤N} a_k w_i^k = Π_{i<n} E_N(β ev w_i)
    sumA_aT            Σ_{k≤N} a_k = E_N(β) − 1
  Lean 4 core only, no axioms.
-/
import ym.ExpProdE
import ym.HaarPolyE

namespace ProdBridgeE

open YMChain HaarE LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the full mask -/
def allT : Nat → List Bool
  | 0 => []
  | n + 1 => true :: allT n

theorem allT_len : ∀ n, (allT n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (allT_len n)

/-- Π_{j<n} f j (last factor outermost, as ExpProdE.prodR) -/
def prodRf (f : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (prodRf f n) (f n)

theorem prodRf_split (f : Nat → R) : ∀ n, prodRf K f (n + 1) = K.mul (f 0) (prodRf K (fun j => f (j + 1)) n)
  | 0 => by show K.mul K.one (f 0) = K.mul (f 0) K.one; lib_ring
  | n + 1 => by
    show K.mul (prodRf K f (n + 1)) (f (n + 1)) = K.mul (f 0) (K.mul (prodRf K (fun j => f (j + 1)) n) (f (n + 1)))
    rw [prodRf_split f n]
    generalize f 0 = a; generalize f (n + 1) = b; generalize prodRf K (fun j => f (j + 1)) n = p
    lib_ring

theorem prodRf_ext (f g : Nat → R) (e : ∀ j, f j = g j) : ∀ n, prodRf K f n = prodRf K g n
  | 0 => rfl
  | n + 1 => by show K.mul (prodRf K f n) (f n) = K.mul (prodRf K g n) (g n); rw [prodRf_ext f g e n, e n]

theorem prodR_eq (cf : Nat → R) (N : Nat) (x : Nat → R) : ∀ P,
    prodR K cf N x P = prodRf K (fun p => expR K cf N (x p)) P
  | 0 => rfl
  | P + 1 => by
    show K.mul (prodR K cf N x P) (expR K cf N (x P)) = K.mul (prodRf K (fun p => expR K cf N (x p)) P) (expR K cf N (x P))
    rw [prodR_eq cf N x P]

theorem pwR_mul (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pwR_mul a b n]
    generalize pwR K a n = u; generalize pwR K b n = w
    lib_ring

/-- a_0 = 0, a_k = c_k β^k (k ≥ 1) -/
def aT (cf : Nat → R) (β : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.mul (cf (k + 1)) (pwR K β (k + 1))

/-- **1 + Σ_{k≤N} a_k w^k = E_N(β w)** -/
theorem ev_trunc (cf : Nat → R) (h0 : cf 0 = K.one) (β x : R) (N : Nat) :
    K.add K.one (sumR K (fun k => K.mul (aT K cf β k) (pwR K x k)) (N + 1)) = expR K cf N (K.mul β x) := by
  unfold expR
  rw [sumR_split, sumR_split]
  rw [sumR_ext K (fun k => K.mul (aT K cf β (k + 1)) (pwR K x (k + 1)))
    (fun k => K.mul (cf (k + 1)) (pwR K (K.mul β x) (k + 1))) (fun k => by
      show K.mul (K.mul (cf (k + 1)) (pwR K β (k + 1))) (pwR K x (k + 1)) = _
      rw [pwR_mul]
      generalize cf (k + 1) = c; generalize pwR K β (k + 1) = b; generalize pwR K x (k + 1) = w
      lib_ring) N, h0]
  show K.add K.one (K.add (K.mul K.zero K.one) _) = K.add (K.mul K.one K.one) _
  generalize sumR K (fun k => K.mul (cf (k + 1)) (pwR K (K.mul β x) (k + 1))) N = s
  lib_ring

/-- **Σ_{k≤N} a_k = E_N(β) − 1** -/
theorem sumA_aT (cf : Nat → R) (h0 : cf 0 = K.one) (β : R) (N : Nat) :
    K.add K.one (PowCertE.sumA K (aT K cf β) (N + 1)) = expR K cf N β := by
  have e : ∀ n, PowCertE.sumA K (aT K cf β) n = sumR K (fun k => K.mul (aT K cf β k) (pwR K K.one k)) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show K.add (PowCertE.sumA K (aT K cf β) n) (aT K cf β n) = K.add (sumR K _ n) (K.mul (aT K cf β n) (pwR K K.one n))
      rw [ih, pw_one' K n]
      generalize aT K cf β n = t; generalize sumR K (fun k => K.mul (aT K cf β k) (pwR K K.one k)) n = s
      lib_ring
  rw [e, ev_trunc K cf h0 β K.one N]
  show expR K cf N (K.mul β K.one) = expR K cf N β
  rw [show K.mul β K.one = β from by lib_ring]

variable {G : Type} {L : Nat} (H : HaarE K O G L)

theorem ev_powC (W : H.A) (y : List G) : ∀ n, H.ev (PowCertE.powC K O H W n) y = pwR K (H.ev W y) n
  | 0 => H.ev_const _ _
  | n + 1 => by
    show H.ev (H.mul (PowCertE.powC K O H W n) W) y = _
    rw [H.ev_mul, ev_powC W y n]; rfl

theorem ev_prodC_all (g : Nat → H.A) (y : List G) : ∀ n k,
    H.ev (HaarPolyE.prodC K O H g k (allT n)) y = prodRf K (fun j => H.ev (g (k + j)) y) n
  | 0, _ => H.ev_const _ _
  | n + 1, k => by
    show H.ev (H.mul (cond true (g k) (H.const K.one)) (HaarPolyE.prodC K O H g (k + 1) (allT n))) y = _
    rw [H.ev_mul, ev_prodC_all g y n (k + 1), prodRf_split]
    show K.mul (H.ev (g k) y) _ = K.mul (H.ev (g (k + 0)) y) _
    rw [Nat.add_zero, prodRf_ext K (fun j => H.ev (g (k + 1 + j)) y) (fun j => H.ev (g (k + (j + 1))) y)
      (fun j => by rw [Nat.add_right_comm k 1 j, Nat.add_assoc k j 1]) n]
    rfl

theorem ev_sumC (a : Nat → R) (w : H.A) (y : List G) : ∀ n,
    H.ev (PowCertE.sumC K O H a w n) y = sumR K (fun k => K.mul (a k) (pwR K (H.ev w y) k)) n
  | 0 => H.ev_const _ _
  | n + 1 => by
    show H.ev (H.add (PowCertE.sumC K O H a w n) (H.mul (H.const (a n)) (PowCertE.powC K O H w n))) y = _
    rw [H.ev_add, H.ev_mul, H.ev_const, ev_sumC a w y n, ev_powC K O H w y n]
    rfl

/-- **the full-mask product of the truncated weights is Π_i E_N(β w_i)** -/
theorem ev_full (cf : Nat → R) (h0 : cf 0 = K.one) (β : R) (N : Nat) (wp : Nat → H.A) (y : List G) (n : Nat) :
    H.ev (HaarPolyE.prodC K O H (HaarPolyE.wC K O H (fun i => PowCertE.sumC K O H (aT K cf β) (wp i) (N + 1)) K.one) 0
      (allT n)) y = prodRf K (fun j => expR K cf N (K.mul β (H.ev (wp j) y))) n := by
  rw [ev_prodC_all]
  refine prodRf_ext K _ _ (fun j => ?_) n
  show H.ev (H.add (H.const K.one) (PowCertE.sumC K O H (aT K cf β) (wp (0 + j)) (N + 1))) y = _
  rw [H.ev_add, H.ev_const, ev_sumC, Nat.zero_add, ev_trunc K cf h0]

end ProdBridgeE

#print axioms ProdBridgeE.prodRf_split
#print axioms ProdBridgeE.prodR_eq
#print axioms ProdBridgeE.pwR_mul
#print axioms ProdBridgeE.ev_trunc
#print axioms ProdBridgeE.sumA_aT
#print axioms ProdBridgeE.ev_prodC_all
#print axioms ProdBridgeE.ev_sumC
#print axioms ProdBridgeE.ev_full

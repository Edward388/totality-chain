/-
  lib/TPTwist.lean — T46 shared library, cycle 770 (G686): twist a(cA)_k = c^k a(A)_k (any n×n, any commutative ring).

    cv_scale     (c^i f_i) ∗ (c^j g_j) = c^k (f ∗ g)_k
    sc c         coefficient-scaling map a_k ↦ c^k a_k on TP N (ring homomorphism: sc_add/mul/neg/zero/one)
    sc_X, sc_iota, sc_idM
    sc_Dm        sc_c(det(I − X·ιA)) = det(I − X·ι(cA))
    inv_twist    det(I − X·ι(cA))⁻¹ = sc_c(det(I − X·ιA)⁻¹);  coeff_inv_twist: a(cA)_k = c^k a(A)_k
  Lean 4 core only, no axioms.
-/
import lib.TPDirichlet

namespace LibTPTwist
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

theorem cv_scale (c : R) : ∀ (k : Nat) (f g : Nat → R),
    cv K (fun i => K.mul (pw K c i) (f i)) (fun j => K.mul (pw K c j) (g j)) k = K.mul (pw K c k) (cv K f g k)
  | 0, f, g => by show K.mul (K.mul K.one (f 0)) (K.mul K.one (g 0)) = K.mul K.one (K.mul (f 0) (g 0)); lib_ring
  | k + 1, f, g => by
    show K.add (K.mul (K.mul (pw K c 0) (f 0)) (K.mul (pw K c (k + 1)) (g (k + 1))))
        (cv K (fun i => K.mul (pw K c (i + 1)) (f (i + 1))) (fun j => K.mul (pw K c j) (g j)) k)
      = K.mul (pw K c (k + 1)) (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
    rw [cv_ext K k _ (fun i => K.mul (pw K c i) (K.mul c (f (i + 1)))) _ _ (fun i => by
        show K.mul (K.mul (pw K c i) c) (f (i + 1)) = _; generalize pw K c i = p; generalize f (i + 1) = a; lib_ring) (fun _ => rfl),
      cv_scale c k, cv_smul_l]
    show K.add (K.mul (K.mul K.one (f 0)) (K.mul (K.mul (pw K c k) c) (g (k + 1)))) (K.mul (pw K c k) (K.mul c (cv K (fun i => f (i + 1)) g k))) = _
    show _ = K.mul (K.mul (pw K c k) c) _
    generalize pw K c k = p; generalize cv K (fun i => f (i + 1)) g k = v; generalize f 0 = a; generalize g (k + 1) = b; lib_ring

def sc (c : R) (N : Nat) (u : TP R N) : TP R N := build N (fun k => K.mul (pw K c k) (coeff K N u k))

theorem coeff_sc (c : R) (N : Nat) (u : TP R N) (k : Nat) (hk : k ≤ N) : coeff K N (sc K c N u) k = K.mul (pw K c k) (coeff K N u k) :=
  coeff_build K N _ k hk

theorem sc_add (c : R) (N : Nat) (u v : TP R N) : sc K c N ((tpR K N).add u v) = (tpR K N).add (sc K c N u) (sc K c N v) :=
  build_ext N _ _ (fun k hk => by
    show K.mul (pw K c k) (coeff K N (build N _) k) = K.add (coeff K N (sc K c N u) k) (coeff K N (sc K c N v) k)
    rw [coeff_build K N _ k hk, coeff_sc K c N u k hk, coeff_sc K c N v k hk]
    generalize pw K c k = p; generalize coeff K N u k = a; generalize coeff K N v k = b; lib_ring)

theorem sc_neg (c : R) (N : Nat) (u : TP R N) : sc K c N ((tpR K N).neg u) = (tpR K N).neg (sc K c N u) :=
  build_ext N _ _ (fun k hk => by
    show K.mul (pw K c k) (coeff K N (build N _) k) = K.neg (coeff K N (sc K c N u) k)
    rw [coeff_build K N _ k hk, coeff_sc K c N u k hk]
    generalize pw K c k = p; generalize coeff K N u k = a; lib_ring)

theorem sc_mul (c : R) (N : Nat) (u v : TP R N) : sc K c N ((tpR K N).mul u v) = (tpR K N).mul (sc K c N u) (sc K c N v) :=
  build_ext N _ _ (fun k hk => by
    show K.mul (pw K c k) (coeff K N (build N _) k) = cv K (coeff K N (sc K c N u)) (coeff K N (sc K c N v)) k
    rw [coeff_build K N _ k hk, LibTraceDet.cv_congr_le K k _ (fun i => K.mul (pw K c i) (coeff K N u i)) _ (fun j => K.mul (pw K c j) (coeff K N v j))
      (fun i hi => coeff_sc K c N u i (Nat.le_trans hi hk)) (fun j hj => coeff_sc K c N v j (Nat.le_trans hj hk)), cv_scale])

theorem sc_zero (c : R) (N : Nat) : sc K c N (tpR K N).zero = (tpR K N).zero :=
  build_ext N _ _ (fun k hk => by
    show K.mul (pw K c k) (coeff K N (build N _) k) = K.zero
    rw [coeff_build K N _ k hk]; generalize pw K c k = p; lib_ring)

theorem sc_dl (c a : R) (N : Nat) : sc K c N (build N (dl K a)) = build N (dl K a) :=
  build_ext N _ _ (fun k hk => by
    show K.mul (pw K c k) (coeff K N (build N (dl K a)) k) = dl K a k
    rw [coeff_build K N _ k hk]
    cases k with
    | zero => show K.mul K.one a = a; lib_ring
    | succ k => show K.mul (pw K c (k + 1)) K.zero = K.zero; generalize pw K c (k + 1) = p; lib_ring)

theorem sc_one (c : R) (N : Nat) : sc K c N (tpR K N).one = (tpR K N).one := sc_dl K c K.one N

theorem sc_iota (c a : R) (N : Nat) : sc K c N (iota K N a) = iota K N a := sc_dl K c a N

theorem sc_X (c : R) (N : Nat) : sc K c N (X K N) = (tpR K N).mul (iota K N c) (X K N) :=
  build_ext N _ _ (fun k hk => by
    show K.mul (pw K c k) (coeff K N (X K N) k) = cv K (coeff K N (iota K N c)) (coeff K N (X K N)) k
    rw [← coeff_mul K N _ _ k hk, coeff_iota_mul K N _ _ k hk]
    show K.mul (pw K c k) (coeff K N (build N (sh K (dl K K.one))) k) = K.mul c (coeff K N (build N (sh K (dl K K.one))) k)
    rw [coeff_build K N _ k hk]
    cases k with
    | zero => show K.mul K.one K.zero = K.mul c K.zero; lib_ring
    | succ k =>
      cases k with
      | zero => show K.mul (K.mul K.one c) K.one = K.mul c K.one; lib_ring
      | succ k => show K.mul (pw K c (k + 2)) K.zero = K.mul c K.zero; generalize pw K c (k + 2) = p; lib_ring)

theorem sc_idM (c : R) (N : Nat) (i j : Nat) : sc K c N (LibDet.idM (tpR K N) i j) = LibDet.idM (tpR K N) i j := by
  show sc K c N (LibLegSum.indK (LibSum.toSemi (tpR K N)) (decide (i = j))) = LibLegSum.indK (LibSum.toSemi (tpR K N)) (decide (i = j))
  cases decide (i = j) with
  | true => exact sc_one K c N
  | false => exact sc_zero K c N

/-- **sc_c(det(I − X·ιA)) = det(I − X·ι(cA)).** -/
theorem sc_Dm (c : R) (N n : Nat) (A : Nat → Nat → R) :
    sc K c N (Dm K N n A) = Dm K N n (fun i j => K.mul c (A i j)) := by
  show sc K c N (LibDet.det (tpR K N) n _) = _
  rw [LibDetHom.det_map (tpR K N) (tpR K N) (sc K c N) (sc_add K c N) (sc_mul K c N) (sc_neg K c N) (sc_zero K c N) (sc_one K c N)]
  apply LibDet.det_ext; intro i j _ _
  show sc K c N ((tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N (A i j)))))
    = (tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N (K.mul c (A i j)))))
  rw [sc_add, sc_idM, sc_neg, sc_mul, sc_X, sc_iota, iota_mul K N]
  generalize iota K N c = a; generalize iota K N (A i j) = b; generalize X K N = x; generalize LibDet.idM (tpR K N) i j = e
  generalize tpR K N = T; lib_ring

/-- **Twist: det(I − X·ι(cA))⁻¹ = sc_c(det(I − X·ιA)⁻¹).** -/
theorem inv_twist (c : R) (N n : Nat) (A : Nat → Nat → R) :
    tinv K N (Dm K N n (fun i j => K.mul c (A i j))) = sc K c N (tinv K N (Dm K N n A)) := by
  refine inv_unique (tpR K N) _ _ _ (mul_tinv K N _ (D0 K N n _)) ?_
  rw [← sc_Dm, ← sc_mul, mul_tinv K N _ (D0 K N n A), sc_one]

/-- **a(cA)_k = c^k a(A)_k.** -/
theorem coeff_inv_twist (c : R) (N n k : Nat) (hk : k ≤ N) (A : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N n (fun i j => K.mul c (A i j)))) k = K.mul (pw K c k) (coeff K N (tinv K N (Dm K N n A)) k) := by
  rw [inv_twist, coeff_sc K c N _ k hk]

end LibTPTwist

#print axioms LibTPTwist.sc_mul
#print axioms LibTPTwist.coeff_inv_twist

#print axioms LibTPTwist.cv_scale
#print axioms LibTPTwist.coeff_sc
#print axioms LibTPTwist.sc_add
#print axioms LibTPTwist.sc_neg
#print axioms LibTPTwist.sc_zero
#print axioms LibTPTwist.sc_dl
#print axioms LibTPTwist.sc_one
#print axioms LibTPTwist.sc_iota
#print axioms LibTPTwist.sc_X
#print axioms LibTPTwist.sc_idM
#print axioms LibTPTwist.sc_Dm
#print axioms LibTPTwist.inv_twist

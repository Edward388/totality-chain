/-
  lang/NsmCoef — T49 (O3') norm side: **coefficients of n·1 and (n·1)^k in ℤ[C_ℓ]**.
    gt_nsm    (n·1)(b) = n·[b = 0]
    gt_npw    ((n·1)^k)(b) = n^k·[b = 0]      (written with LibRing.pw on Int)
  So B B̄ = N(α)^(ℓ−2) with N(α) = p·1 has coefficients p^(ℓ−2)·[b = 0] — the form WWbar.ww needs.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.WWbar

namespace NsmCoef

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

variable (m : Nat)

theorem gt_nsm : ∀ n (b : Zp m), gt LibInt.intR m (Frobenius.nsm (gring LibInt.intR m) n (gring LibInt.intR m).one) b
    = Int.ofNat n * delta LibInt.intR b (ring m).zero
  | 0, b => by
    show gt LibInt.intR m (gzero LibInt.intR m) b = _
    unfold gzero; rw [gt_tb]
    show (0 : Int) = 0 * delta LibInt.intR b (ring m).zero
    lib_int
  | n + 1, b => by
    show gt LibInt.intR m (gadd LibInt.intR m (Frobenius.nsm (gring LibInt.intR m) n (gring LibInt.intR m).one)
      (gone LibInt.intR m)) b = _
    unfold gadd; rw [gt_tb, gt_nsm n b, WWbar.gt_one]
    show Int.ofNat n * delta LibInt.intR b (ring m).zero + delta LibInt.intR b (ring m).zero
      = Int.ofNat (n + 1) * delta LibInt.intR b (ring m).zero
    rw [show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl]
    lib_int

theorem gt_npw (c : Int)
    (x : V Int (m + 1)) (hx : ∀ b, gt LibInt.intR m x b = c * delta LibInt.intR b (ring m).zero) :
    ∀ k (b : Zp m), gt LibInt.intR m (Frobenius.pw (gring LibInt.intR m) x k) b
      = LibRing.pw LibInt.intR c k * delta LibInt.intR b (ring m).zero
  | 0, b => by
    show gt LibInt.intR m (gone LibInt.intR m) b = LibRing.pw LibInt.intR c 0 * delta LibInt.intR b (ring m).zero
    rw [WWbar.gt_one]
    show delta LibInt.intR b (ring m).zero = 1 * delta LibInt.intR b (ring m).zero
    lib_int
  | k + 1, b => by
    show gt LibInt.intR m (gmul LibInt.intR m (Frobenius.pw (gring LibInt.intR m) x k) x) b = _
    have hx' : x = ModSq.sc m c (gone LibInt.intR m) :=
      ext LibInt.intR m _ _ (fun y => by unfold ModSq.sc; rw [gt_tb, hx y, WWbar.gt_one])
    rw [hx', GroupRing.gm_comm, WWbar.sc_mul_l, gm_one, ← hx', gt_npw c x hx k b]
    show c * (LibRing.pw LibInt.intR c k * delta LibInt.intR b (ring m).zero)
      = (LibRing.pw LibInt.intR c k * c) * delta LibInt.intR b (ring m).zero
    generalize LibRing.pw LibInt.intR c k = P
    generalize delta LibInt.intR b (ring m).zero = D
    lib_int

end NsmCoef

#print axioms NsmCoef.gt_nsm
#print axioms NsmCoef.gt_npw

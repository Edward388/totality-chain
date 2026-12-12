/-
  lang/LucLTE — T43, cycle 498: r | U_e(s) and r ∤ m ⇒ r ∤ U_m(V_e(s))   (the Lucas analogue of ValGeo.gN_rpart's core).

    vu_rel      V_k + s·U_k = 2·U_{k+1}            (ℕ, two-step induction)
    lu_twou     in a commutative ring with u² = 1 and t′ + 2 = 2u:  U_k(t′ + 2)·u = k·u^k
    luc_ndv     r ≥ 2 (any modulus), r | U_e(s), V_e(s) = t′ + 2, r ∤ m ⇒ r ∤ U_m(t′ + 2)
  Modulo r: U_e ≡ 0 gives V_e ≡ 2U_{e+1} and U_{e+1}² ≡ 1 (Cassini), so V_e ≡ 2u with u² = 1 and U_m(V_e) ≡ m·u^(m−1).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.LucRank
import lang.ChebInf
import lang.ChebCong
import lang.OrdQ

namespace Cheb

open FTAChain ZMod

theorem vu_rel2 (t : Nat) : ∀ k, (cd t k).1 + (t + 2) * (lu t k).1 = 2 * (lu t (k + 1)).1 ∧
    (cd t (k + 1)).1 + (t + 2) * (lu t (k + 1)).1 = 2 * (lu t (k + 1 + 1)).1
  | 0 => by
    refine ⟨?_, ?_⟩
    · show 2 + (t + 2) * 0 = 2 * (0 + 1); lib_nat
    · show (2 + t) + (t + 2) * (0 + 1) = 2 * ((0 + 1) + (t * (0 + 1) + 1)); lib_nat
  | k + 1 => by
    obtain ⟨h0, h1⟩ := vu_rel2 t k
    refine ⟨h1, ?_⟩
    have R1 := rec2 t k
    have R2 := lu_rec t k
    have R3 := lu_rec t (k + 1)
    rw [show k + 1 + 2 = k + 1 + 1 + 1 by lib_nat] at R3
    rw [show k + 2 = k + 1 + 1 by lib_nat] at R2
    generalize (cd t (k + 1 + 1)).1 = c2 at R1 ⊢
    generalize (cd t (k + 1)).1 = c1 at R1 h1
    generalize (cd t k).1 = c0 at R1 h0
    generalize (lu t (k + 1 + 1 + 1)).1 = u3 at R3 ⊢
    generalize (lu t (k + 1 + 1)).1 = u2 at R2 R3 h1 ⊢
    generalize (lu t (k + 1)).1 = u1 at R2 R3 h0 h1
    generalize (lu t k).1 = u0 at R2 h0
    apply add_rc (c0 + (t + 2) * u0)
    calc c2 + (t + 2) * u2 + (c0 + (t + 2) * u0) = (c2 + c0) + (t + 2) * (u2 + u0) := by lib_nat
      _ = (t + 2) * c1 + (t + 2) * ((t + 2) * u1) := by rw [R1, R2]
      _ = (t + 2) * (c1 + (t + 2) * u1) := by lib_nat
      _ = (t + 2) * (2 * u2) := by rw [h1]
      _ = 2 * ((t + 2) * u2) := by lib_nat
      _ = 2 * (u3 + u1) := by rw [R3]
      _ = 2 * u3 + 2 * u1 := by lib_nat
      _ = 2 * u3 + (c0 + (t + 2) * u0) := by rw [h0]

theorem vu_rel (t k : Nat) : (cd t k).1 + (t + 2) * (lu t k).1 = 2 * (lu t (k + 1)).1 := (vu_rel2 t k).1

variable {R : Type} (K : DetChain.CRing R)

theorem lu_twou (t' : Nat) (u : R) (hu : K.mul u u = K.one) (ht : K.add (emb K t') (K.add K.one K.one) = K.add u u) : ∀ k,
    K.mul (emb K (lu t' k).1) u = K.mul (emb K k) (Frobenius.pw K u k) ∧
    K.mul (emb K (lu t' k).2) u = K.add (K.mul (emb K (k + 1)) (Frobenius.pw K u (k + 1))) (K.neg (K.mul (emb K k) (Frobenius.pw K u k)))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.mul K.zero u = K.mul K.zero K.one; lib_ring
    · show K.mul (K.add K.zero K.one) u = K.add (K.mul (K.add K.zero K.one) (K.mul K.one u)) (K.neg (K.mul K.zero K.one)); lib_ring
  | k + 1 => by
    obtain ⟨h0, h1⟩ := lu_twou t' u hu ht k
    have hA : K.mul (emb K (lu t' (k + 1)).1) u = K.mul (emb K (k + 1)) (Frobenius.pw K u (k + 1)) := by
      show K.mul (emb K ((lu t' k).1 + (lu t' k).2)) u = _
      rw [emb_add]
      calc _ = K.add (K.mul (emb K (lu t' k).1) u) (K.mul (emb K (lu t' k).2) u) := by lib_ring
        _ = _ := by rw [h0, h1]; lib_ring
    refine ⟨hA, ?_⟩
    have het : emb K t' = K.add (K.add u u) (K.neg (K.add K.one K.one)) := by
      calc emb K t' = K.add (K.add (emb K t') (K.add K.one K.one)) (K.neg (K.add K.one K.one)) := by lib_ring
        _ = _ := by rw [ht]
    show K.mul (emb K (t' * (lu t' (k + 1)).1 + (lu t' k).2)) u = _
    rw [emb_add, emb_mul, het]
    calc _ = K.add (K.mul (K.add (K.add u u) (K.neg (K.add K.one K.one))) (K.mul (emb K (lu t' (k + 1)).1) u))
          (K.mul (emb K (lu t' k).2) u) := by lib_ring
      _ = _ := by
        rw [hA, h1]
        show _ = K.add (K.mul (emb K (k + 1 + 1)) (K.mul (K.mul (Frobenius.pw K u k) u) u))
          (K.neg (K.mul (emb K (k + 1)) (K.mul (Frobenius.pw K u k) u)))
        show K.add (K.mul _ (K.mul (emb K (k + 1)) (K.mul (Frobenius.pw K u k) u)))
          (K.add (K.mul (emb K (k + 1)) (K.mul (Frobenius.pw K u k) u)) (K.neg (K.mul (emb K k) (Frobenius.pw K u k)))) = _
        have e1 : emb K (k + 1) = K.add (emb K k) K.one := rfl
        have e2 : emb K (k + 1 + 1) = K.add (K.add (emb K k) K.one) K.one := rfl
        rw [e2, e1]
        generalize Frobenius.pw K u k = P
        generalize emb K k = E
        calc _ = K.add (K.add (K.mul (K.add (K.add E K.one) K.one) (K.mul (K.mul P u) u))
                (K.neg (K.mul (K.add E K.one) (K.mul P u))))
              (K.mul (K.mul E P) (K.add (K.mul u u) (K.neg K.one))) := by lib_ring
          _ = _ := by rw [hu]; lib_ring

theorem luc_ndv (t t' l e m : Nat)
    (hU : Dv (l + 1 + 1) (lu t e).1) (hv : (cd t e).1 = t' + 2) (hm : Dv (l + 1 + 1) m → False) :
    Dv (l + 1 + 1) (lu t' m).1 → False := by
  intro h
  have K0 := emb_dv (l + 1) _ hU
  have hc := congrArg (emb (ring (l + 1))) (cassini t e)
  rw [emb_add, emb_mul, emb_mul, K0] at hc
  have hu : (ring (l + 1)).mul (emb (ring (l + 1)) (lu t (e + 1)).1) (emb (ring (l + 1)) (lu t (e + 1)).1) = (ring (l + 1)).one := by
    rw [hc]
    show (ring (l + 1)).add ((ring (l + 1)).mul (ring (l + 1)).zero (emb (ring (l + 1)) (lu t (e + 2)).1)) ((ring (l + 1)).add (ring (l + 1)).zero (ring (l + 1)).one) = _
    lib_ring
  have hvr := congrArg (emb (ring (l + 1))) (vu_rel t e)
  rw [emb_add, emb_mul, emb_mul, K0, hv, emb_add] at hvr
  have ht : (ring (l + 1)).add (emb (ring (l + 1)) t') ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one) =
      (ring (l + 1)).add (emb (ring (l + 1)) (lu t (e + 1)).1) (emb (ring (l + 1)) (lu t (e + 1)).1) := by
    have e2 : emb (ring (l + 1)) 2 = (ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one := by
      show (ring (l + 1)).add ((ring (l + 1)).add (ring (l + 1)).zero (ring (l + 1)).one) (ring (l + 1)).one = _; lib_ring
    rw [e2] at hvr
    calc _ = (ring (l + 1)).add ((ring (l + 1)).add (emb (ring (l + 1)) t') ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one))
          ((ring (l + 1)).mul (emb (ring (l + 1)) (t + 2)) (ring (l + 1)).zero) := by lib_ring
      _ = _ := by rw [hvr]; lib_ring
  generalize emb (ring (l + 1)) (lu t (e + 1)).1 = u at hu ht
  have hk := (lu_twou (ring (l + 1)) t' u hu ht m).1
  rw [emb_dv (l + 1) _ h] at hk
  have hpu : (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) u m) (Frobenius.pw (ring (l + 1)) u m) = (ring (l + 1)).one := by
    rw [← Frobenius.pw_mul, hu]; exact OrdQ.pw_one1 _ m
  apply hm
  apply dv_of_emb (l + 1) m
  calc emb (ring (l + 1)) m = (ring (l + 1)).mul ((ring (l + 1)).mul (emb (ring (l + 1)) m) (Frobenius.pw (ring (l + 1)) u m))
        (Frobenius.pw (ring (l + 1)) u m) := by
        rw [show (ring (l + 1)).mul ((ring (l + 1)).mul (emb (ring (l + 1)) m) (Frobenius.pw (ring (l + 1)) u m))
          (Frobenius.pw (ring (l + 1)) u m) = (ring (l + 1)).mul (emb (ring (l + 1)) m)
            ((ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) u m) (Frobenius.pw (ring (l + 1)) u m)) by lib_ring, hpu]; lib_ring
    _ = (ring (l + 1)).mul ((ring (l + 1)).mul (ring (l + 1)).zero u) (Frobenius.pw (ring (l + 1)) u m) := by rw [hk]
    _ = (ring (l + 1)).zero := by lib_ring

end Cheb

#print axioms Cheb.vu_rel2
#print axioms Cheb.vu_rel
#print axioms Cheb.lu_twou
#print axioms Cheb.luc_ndv

/-
  lib/CRealGeom.lean — T46 shared library: the geometric series in an Archimedean ordered field (K, P, F), 1 ≠ 0,
  and its limit as Cauchy reals.
    gs r n                  Σ_{i<n} r^i
    gs_mul                  (1 − r) Σ_{i<n} r^i = 1 − r^n
    pw_anti                 0 ≤ q ≤ 1 ⇒ q^(N+k) ≤ q^N
    cast_pw_le              n q^n ≤ Σ_{i<n} q^i   (0 ≤ q ≤ 1)
    cast_pw_u               n q^n (1 − q) ≤ 1
    pw_small_q              0 ≤ q, 1 − q > 0, C ≥ 0 ⇒ q^n C ≤ e for all large n   (Archimedean; no division by q)
    pw_abs                  |r| ≤ q ⇒ |r^n| ≤ q^n
    geom_close              |r| ≤ q < 1, w (1 − r) = 1 ⇒ |Σ_{i<n} r^i − w| ≤ q^n w
    geom_conv               Σ_{i<n} r^i → 1/(1 − r) as Cauchy reals
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRealLimMul
import lib.GeomCauchy

namespace LibCRealGeom
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- Σ_{i<n} r^i. -/
def gs (r : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gs r n) (LibGeomCauchy.pw K r n)

theorem gs_mul (r : R) : ∀ n, K.mul (sub K K.one r) (gs K r n) = sub K K.one (LibGeomCauchy.pw K r n)
  | 0 => by show K.mul (sub K K.one r) K.zero = sub K K.one K.one; unfold sub; lib_ring
  | n + 1 => by
    have ih := gs_mul r n
    show K.mul (sub K K.one r) (K.add (gs K r n) (LibGeomCauchy.pw K r n))
      = sub K K.one (K.mul (LibGeomCauchy.pw K r n) r)
    unfold sub at ih ⊢
    lib_lc K [ih] [K.one]

theorem pw_anti {q : R} (hq : P.nn q) (hq1 : le K P q K.one) (N : Nat) : ∀ k,
    le K P (LibGeomCauchy.pw K q (N + k)) (LibGeomCauchy.pw K q N)
  | 0 => le_refl K P _
  | k + 1 => by
    refine le_trans K P ?_ (pw_anti hq hq1 N k)
    show P.nn (sub K (LibGeomCauchy.pw K q (N + k)) (K.mul (LibGeomCauchy.pw K q (N + k)) q))
    have e : sub K (LibGeomCauchy.pw K q (N + k)) (K.mul (LibGeomCauchy.pw K q (N + k)) q)
        = K.mul (LibGeomCauchy.pw K q (N + k)) (sub K K.one q) := by unfold sub; lib_ring
    rw [e]; exact P.nn_mul _ _ (LibGeomCauchy.pw_nn K P hq _) hq1

theorem cast_pw_le {q : R} (hq : P.nn q) (hq1 : le K P q K.one) : ∀ n,
    le K P (K.mul (castN K n) (LibGeomCauchy.pw K q n)) (gs K q n)
  | 0 => by
    show P.nn (sub K K.zero (K.mul K.zero K.one))
    have e : sub K K.zero (K.mul K.zero K.one) = K.zero := by unfold sub; lib_ring
    rw [e]; exact P.nn_zero
  | n + 1 => by
    have ih := cast_pw_le hq hq1 n
    have a1 : le K P (K.mul (K.mul (castN K n) (LibGeomCauchy.pw K q n)) q) (K.mul (castN K n) (LibGeomCauchy.pw K q n)) := by
      show P.nn (sub K (K.mul (castN K n) (LibGeomCauchy.pw K q n)) (K.mul (K.mul (castN K n) (LibGeomCauchy.pw K q n)) q))
      have e : sub K (K.mul (castN K n) (LibGeomCauchy.pw K q n)) (K.mul (K.mul (castN K n) (LibGeomCauchy.pw K q n)) q)
          = K.mul (K.mul (castN K n) (LibGeomCauchy.pw K q n)) (sub K K.one q) := by unfold sub; lib_ring
      rw [e]; exact P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_castN K P n) (LibGeomCauchy.pw_nn K P hq n)) hq1
    have a2 : le K P (K.mul (LibGeomCauchy.pw K q n) q) (LibGeomCauchy.pw K q n) := pw_anti K P hq hq1 n 1
    have s := le_add2 K P (le_trans K P a1 ih) a2
    show le K P (K.mul (K.add K.one (castN K n)) (K.mul (LibGeomCauchy.pw K q n) q)) (K.add (gs K q n) (LibGeomCauchy.pw K q n))
    have e : K.mul (K.add K.one (castN K n)) (K.mul (LibGeomCauchy.pw K q n) q)
        = K.add (K.mul (K.mul (castN K n) (LibGeomCauchy.pw K q n)) q) (K.mul (LibGeomCauchy.pw K q n) q) := by lib_ring
    rw [e]; exact s

theorem cast_pw_u {q : R} (hq : P.nn q) (hq1 : le K P q K.one) (n : Nat) :
    le K P (K.mul (sub K K.one q) (K.mul (castN K n) (LibGeomCauchy.pw K q n))) K.one := by
  have a := le_mul_left K P hq1 (cast_pw_le K P hq hq1 n)
  rw [gs_mul] at a
  refine le_trans K P a ?_
  show P.nn (sub K K.one (sub K K.one (LibGeomCauchy.pw K q n)))
  have e : sub K K.one (sub K K.one (LibGeomCauchy.pw K q n)) = LibGeomCauchy.pw K q n := by unfold sub; lib_ring
  rw [e]; exact LibGeomCauchy.pw_nn K P hq n

include F in
theorem pw_small_q (arch : ∀ x, ∃ n, le K P x (castN K n)) {q : R} (hq : P.nn q) (hu : PosE K P (sub K K.one q))
    (C : R) (hC : P.nn C) {e : R} (he : PosE K P e) :
    ∃ N, ∀ n, N ≤ n → le K P (K.mul (LibGeomCauchy.pw K q n) C) e := by
  have hq1 : le K P q K.one := hu.1
  let u := sub K K.one q
  obtain ⟨N, hN⟩ := arch (K.mul C (K.mul (F.inv u) (F.inv e)))
  have hiu := F.mul_inv u hu.2
  have hie := F.mul_inv e he.2
  have c0 : P.nn (K.mul (LibGeomCauchy.pw K q N) (K.mul u e)) :=
    P.nn_mul _ _ (LibGeomCauchy.pw_nn K P hq N) (P.nn_mul _ _ hu.1 he.1)
  have m := le_mul_left K P c0 hN
  have e1 : K.mul (K.mul (LibGeomCauchy.pw K q N) (K.mul u e)) (K.mul C (K.mul (F.inv u) (F.inv e)))
      = K.mul (LibGeomCauchy.pw K q N) C := by
    have t : K.mul (K.mul u (F.inv u)) (K.mul e (F.inv e)) = K.one := by rw [hiu, hie]; lib_ring
    lib_lc K [t] [K.mul (LibGeomCauchy.pw K q N) C]
  rw [e1] at m
  have m2 := le_mul_left K P he.1 (cast_pw_u K P hq hq1 N)
  have e2 : K.mul e (K.mul u (K.mul (castN K N) (LibGeomCauchy.pw K q N)))
      = K.mul (K.mul (LibGeomCauchy.pw K q N) (K.mul u e)) (castN K N) := by lib_ring
  have e3 : K.mul e K.one = e := by lib_ring
  rw [e2, e3] at m2
  have mN := le_trans K P m m2
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  rw [← hk]
  have a := le_mul_left K P hC (pw_anti K P hq hq1 N k)
  have e4 : ∀ x, K.mul C x = K.mul x C := fun x => by lib_ring
  rw [e4, e4] at a
  exact le_trans K P a mN

theorem close_one : Close K P K.one K.one K.zero := by
    constructor
    · show P.nn (sub K K.one (sub K K.one K.zero))
      have e : sub K K.one (sub K K.one K.zero) = K.zero := by unfold sub; lib_ring
      rw [e]; exact P.nn_zero
    · show P.nn (sub K K.one (sub K K.zero K.one))
      have e : sub K K.one (sub K K.zero K.one) = K.add K.one K.one := by unfold sub; lib_ring
      rw [e]; exact P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)

theorem close_self (w : R) (hwn : P.nn w) : Close K P w w K.zero := by
    constructor
    · show P.nn (sub K w (sub K w K.zero))
      have e : sub K w (sub K w K.zero) = K.zero := by unfold sub; lib_ring
      rw [e]; exact P.nn_zero
    · show P.nn (sub K w (sub K K.zero w))
      have e : sub K w (sub K K.zero w) = K.add w w := by unfold sub; lib_ring
      rw [e]; exact P.nn_add _ _ hwn hwn

include F h10 in
theorem pw_abs {r q : R} (hr : Close K P q r K.zero) : ∀ n,
    Close K P (LibGeomCauchy.pw K q n) (LibGeomCauchy.pw K r n) K.zero
  | 0 => close_one K P
  | n + 1 => close_mul K P F h10 (pw_abs hr n) hr

include F h10 in
theorem geom_close {r q w : R} (hr : Close K P q r K.zero) (hw : K.mul (sub K K.one r) w = K.one) (hwn : P.nn w) (n : Nat) :
    Close K P (K.mul (LibGeomCauchy.pw K q n) w) (gs K r n) w := by
  have c := close_mul K P F h10 (pw_abs K P F h10 hr n) (close_self K P w hwn)
  have c2 := close_neg K P c
  apply close_of_sub K P
  have hs := gs_mul K r n
  have e : sub K (gs K r n) w = K.neg (K.mul (LibGeomCauchy.pw K r n) w) := by
    unfold sub at hs hw ⊢
    lib_lc K [hs, hw] [w, K.neg (gs K r n)]
  have z : K.neg K.zero = K.zero := by lib_ring
  rw [e]; rw [z] at c2; exact c2

include F h10 in
/-- **Geometric series**: |r| ≤ q < 1 ⇒ Σ_{i<n} r^i → 1/(1 − r) (as Cauchy reals). -/
theorem geom_conv (arch : ∀ x, ∃ n, le K P x (castN K n)) {r q w : R} (hq : P.nn q) (hu : PosE K P (sub K K.one q))
    (hr : Close K P q r K.zero) (hw : K.mul (sub K K.one r) w = K.one) (hwn : P.nn w) :
    Conv K P (fun n => ofR K P (gs K r n)) (ofR K P w) := fun e he => by
  obtain ⟨N, hN⟩ := pw_small_q K P F arch hq hu w hwn he
  refine ⟨N, fun n hn δ hδ => ⟨0, fun _ _ => ?_⟩⟩
  exact close_mono K P (le_trans K P (hN n hn) (le_add_pos K P e hδ.1)) (geom_close K P F h10 hr hw hwn n)

end LibCRealGeom

#print axioms LibCRealGeom.gs_mul
#print axioms LibCRealGeom.pw_anti
#print axioms LibCRealGeom.cast_pw_le
#print axioms LibCRealGeom.cast_pw_u
#print axioms LibCRealGeom.pw_small_q
#print axioms LibCRealGeom.close_one
#print axioms LibCRealGeom.close_self
#print axioms LibCRealGeom.pw_abs
#print axioms LibCRealGeom.geom_close
#print axioms LibCRealGeom.geom_conv

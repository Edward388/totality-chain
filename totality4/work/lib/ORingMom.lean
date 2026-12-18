/-
  lib/ORingMom.lean — T46 shared library: the first geometric moment Σ_(k<n) k r^k in an ordered commutative ring.
    mom_tele    (1 − r)^2 Σ_(k<n) k r^k = r + n r^(n+1) − n r^n − r^(n+1)
    cast_nn     0 ≤ 1  ⇒  0 ≤ n (castN)
    mom_bound   0 ≤ r ≤ 1  ⇒  0 ≤ (1 − r)^2 Σ_(k<n) k r^k ≤ r
    mom_dom     c ≥ 0, 0 ≤ r ≤ 1, |x_k| ≤ c k r^k  ⇒  |(1 − r)^2 Σ_(k<n) x_k| ≤ c r
    qmom_dom    the same over the rationals
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QBnd

namespace LibORingMom
open DetChain YMChain LibORingBnd LibORingGeo LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- k r^k. -/
def mt (r : R) (k : Nat) : R := K.mul (castN K k) (LibRing.pw K r k)

theorem mom_tele (r : R) : ∀ n : Nat,
    K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (sN K (mt K r) n)
      = K.add (K.add r (K.mul (castN K n) (LibRing.pw K r (n + 1))))
          (K.neg (K.add (K.mul (castN K n) (LibRing.pw K r n)) (LibRing.pw K r (n + 1))))
  | 0 => by
    show K.mul _ K.zero = K.add (K.add r (K.mul K.zero (K.mul K.one r))) (K.neg (K.add (K.mul K.zero K.one) (K.mul K.one r)))
    lib_ring
  | n + 1 => by
    show K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (K.add (sN K (mt K r) n) (mt K r n)) = _
    rw [show K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (K.add (sN K (mt K r) n) (mt K r n))
      = K.add (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (sN K (mt K r) n))
          (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (mt K r n)) from by lib_ring, mom_tele r n]
    show _ = K.add (K.add r (K.mul (K.add K.one (castN K n)) (K.mul (K.mul (LibRing.pw K r n) r) r)))
      (K.neg (K.add (K.mul (K.add K.one (castN K n)) (K.mul (LibRing.pw K r n) r)) (K.mul (K.mul (LibRing.pw K r n) r) r)))
    show K.add (K.add (K.add r (K.mul (castN K n) (K.mul (LibRing.pw K r n) r)))
        (K.neg (K.add (K.mul (castN K n) (LibRing.pw K r n)) (K.mul (LibRing.pw K r n) r))))
      (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (K.mul (castN K n) (LibRing.pw K r n))) = _
    lib_ring

theorem cast_nn (h01 : O.le K.zero K.one) : ∀ n : Nat, O.le K.zero (castN K n)
  | 0 => O.le_refl _
  | n + 1 => le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h01 (cast_nn h01 n))

theorem mt_nn (r : R) (h0 : O.le K.zero r) (h01 : O.le K.zero K.one) (k : Nat) : O.le K.zero (mt K r k) :=
  O.mul_nonneg _ _ (cast_nn K O h01 k) (pow_nn K O r h0 h01 k)

theorem sN_nn (f : Nat → R) (h : ∀ k, O.le K.zero (f k)) : ∀ n, O.le K.zero (sN K f n)
  | 0 => O.le_refl _
  | n + 1 => le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (sN_nn f h n) (h n))

theorem mom_bound (r : R) (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    And (O.le K.zero (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (sN K (mt K r) n)))
      (O.le (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (sN K (mt K r) n)) r) := by
  have h1r : O.le K.zero (K.add K.one (K.neg r)) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg r)))
  refine ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ h1r h1r) (sN_nn K O _ (mt_nn K O r h0 h01) n), ?_⟩
  rw [mom_tele]
  have hp1 : O.le K.zero (LibRing.pw K r (n + 1)) := pow_nn K O r h0 h01 (n + 1)
  have hq : O.le K.zero (K.mul (K.mul (castN K n) (LibRing.pw K r n)) (K.add K.one (K.neg r))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (cast_nn K O h01 n) (pow_nn K O r h0 h01 n)) h1r
  have hs := O.add_le_add _ _ _ _ hp1 hq
  have hneg := le_neg K O hs
  have h2 := O.add_le_add _ _ _ _ (O.le_refl r) hneg
  have e1 : K.add r (K.neg (K.add (LibRing.pw K r (n + 1))
        (K.mul (K.mul (castN K n) (LibRing.pw K r n)) (K.add K.one (K.neg r)))))
      = K.add (K.add r (K.mul (castN K n) (LibRing.pw K r (n + 1))))
          (K.neg (K.add (K.mul (castN K n) (LibRing.pw K r n)) (LibRing.pw K r (n + 1)))) := by
    show K.add r (K.neg (K.add (K.mul (LibRing.pw K r n) r)
        (K.mul (K.mul (castN K n) (LibRing.pw K r n)) (K.add K.one (K.neg r)))))
      = K.add (K.add r (K.mul (castN K n) (K.mul (LibRing.pw K r n) r)))
          (K.neg (K.add (K.mul (castN K n) (LibRing.pw K r n)) (K.mul (LibRing.pw K r n) r)))
    lib_ring
  have e2 : K.add r (K.neg (K.add K.zero K.zero)) = r := by lib_ring
  exact le_congr K O e1 e2 h2

/-- **Domination by the first geometric moment.** -/
theorem mom_dom (c r : R) (x : Nat → R) (hc : O.le K.zero c) (h0 : O.le K.zero r) (h1 : O.le r K.one)
    (h01 : O.le K.zero K.one) (h : ∀ k, Bnd K O (K.mul c (mt K r k)) (x k)) (n : Nat) :
    Bnd K O (K.mul c r) (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (sN K x n)) := by
  have hs := bnd_sN K O _ x h (O.le_refl K.zero) n
  have h1r : O.le K.zero (K.add K.one (K.neg r)) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg r)))
  have hsc := bnd_scale K O (O.mul_nonneg _ _ h1r h1r) hs
  have e : ∀ m, sN K (fun k => K.mul c (mt K r k)) m = K.mul c (sN K (mt K r) m) := by
    intro m
    induction m with
    | zero => show K.zero = K.mul c K.zero; lib_ring
    | succ m ih =>
      show K.add (sN K (fun k => K.mul c (mt K r k)) m) (K.mul c (mt K r m)) = K.mul c (K.add (sN K (mt K r) m) (mt K r m))
      rw [ih]; lib_ring
  rw [e] at hsc
  have hb := (mom_bound K O r h0 h1 h01 n).2
  have hmono : O.le (K.mul (K.mul (K.add K.one (K.neg r)) (K.add K.one (K.neg r))) (K.mul c (sN K (mt K r) n))) (K.mul c r) :=
    le_congr K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ hb hc)
  exact bnd_mono K O hmono hsc
end

open LibRat LibRatORing in
theorem qmom_dom (c r : Q) (x : Nat → Q) (hc : ratO.le ratR.zero c) (h0 : ratO.le ratR.zero r) (h1 : ratO.le r ratR.one)
    (h : ∀ k, Bnd ratR ratO (ratR.mul c (mt ratR r k)) (x k)) (n : Nat) :
    Bnd ratR ratO (ratR.mul c r) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r))) (sN ratR x n)) :=
  mom_dom ratR ratO c r x hc h0 h1 LibQBnd.q01 h n

end LibORingMom

#print axioms LibORingMom.mom_tele
#print axioms LibORingMom.cast_nn
#print axioms LibORingMom.mt_nn
#print axioms LibORingMom.sN_nn
#print axioms LibORingMom.mom_bound
#print axioms LibORingMom.mom_dom
#print axioms LibORingMom.qmom_dom

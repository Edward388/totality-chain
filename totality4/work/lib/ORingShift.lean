/-
  lib/ORingShift.lean — T46 shared library: shifted tails Σ_(k<n) x_(m+k) under polynomial geometric weights
  (lib/ORingMom2.wt), and the head + tail split of partial sums.
    castN_add', pw_add'   castN (m + k) = castN m + castN k,  r^(m+k) = r^m r^k
    wt_shift      wt c0 c1 c2 r (m + k) = r^m · wt c0' c1' c2 r k,  c0' = c0 + c1 m + c2 m^2,  c1' = c1 + 2 c2 m
    sN_split      Σ_(k<m+n) f k = Σ_(k<m) f k + Σ_(k<n) f (m + k)
    shift_dom     |x_(m+k)| ≤ wt (m+k)  ⇒  |(1 − r)^3 Σ_(k<n) x_(m+k)| ≤ r^m (c0' (1 − r)^2 + c1' r (1 − r) + c2 r (1 + r))
    qshift_dom    the same over the rationals
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingShrink

namespace LibORingShift
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom LibORingMom2 LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem castN_add' (m : Nat) : ∀ k, castN K (m + k) = K.add (castN K m) (castN K k)
  | 0 => by show castN K m = K.add (castN K m) K.zero; lib_ring
  | k + 1 => by
    show K.add K.one (castN K (m + k)) = K.add (castN K m) (K.add K.one (castN K k))
    rw [castN_add' m k]; lib_ring

theorem pw_add' (r : R) (m : Nat) : ∀ k, LibRing.pw K r (m + k) = K.mul (LibRing.pw K r m) (LibRing.pw K r k)
  | 0 => by show LibRing.pw K r m = K.mul (LibRing.pw K r m) K.one; lib_ring
  | k + 1 => by
    show K.mul (LibRing.pw K r (m + k)) r = K.mul (LibRing.pw K r m) (K.mul (LibRing.pw K r k) r)
    rw [pw_add' r m k]; lib_ring

/-- shifted constant coefficient c0 + c1 m + c2 m^2. -/
def s0 (c0 c1 c2 : R) (m : Nat) : R := K.add (K.add c0 (K.mul c1 (castN K m))) (K.mul c2 (K.mul (castN K m) (castN K m)))
/-- shifted linear coefficient c1 + 2 c2 m. -/
def s1 (c1 c2 : R) (m : Nat) : R := K.add c1 (K.mul (K.add c2 c2) (castN K m))

theorem wt_shift (c0 c1 c2 r : R) (m k : Nat) :
    wt K c0 c1 c2 r (m + k) = K.mul (LibRing.pw K r m) (wt K (s0 K c0 c1 c2 m) (s1 K c1 c2 m) c2 r k) := by
  show K.add (K.add (K.mul c0 (LibRing.pw K r (m + k))) (K.mul c1 (K.mul (castN K (m + k)) (LibRing.pw K r (m + k)))))
      (K.mul c2 (K.mul (K.mul (castN K (m + k)) (castN K (m + k))) (LibRing.pw K r (m + k)))) = _
  rw [castN_add', pw_add']
  show _ = K.mul (LibRing.pw K r m) (K.add (K.add (K.mul (s0 K c0 c1 c2 m) (LibRing.pw K r k))
      (K.mul (s1 K c1 c2 m) (K.mul (castN K k) (LibRing.pw K r k))))
      (K.mul c2 (K.mul (K.mul (castN K k) (castN K k)) (LibRing.pw K r k))))
  unfold s0 s1; lib_ring

theorem sN_split (f : Nat → R) (m : Nat) : ∀ n, sN K f (m + n) = K.add (sN K f m) (sN K (fun k => f (m + k)) n)
  | 0 => by show sN K f m = K.add (sN K f m) K.zero; lib_ring
  | n + 1 => by
    show K.add (sN K f (m + n)) (f (m + n)) = K.add (sN K f m) (K.add (sN K (fun k => f (m + k)) n) (f (m + n)))
    rw [sN_split f m n]; lib_ring

theorem wt_scale (a c0 c1 c2 r : R) (k : Nat) :
    K.mul a (wt K c0 c1 c2 r k) = wt K (K.mul a c0) (K.mul a c1) (K.mul a c2) r k := by
  unfold wt; lib_ring

/-- **Domination of a shifted tail.** -/
theorem shift_dom (c0 c1 c2 r : R) (x : Nat → R) (m : Nat) (hc0 : O.le K.zero c0) (hc1 : O.le K.zero c1)
    (hc2 : O.le K.zero c2) (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one)
    (h : ∀ k, Bnd K O (wt K c0 c1 c2 r (m + k)) (x (m + k))) (n : Nat) :
    Bnd K O (K.mul (LibRing.pw K r m) (K.add (K.add (K.mul (s0 K c0 c1 c2 m) (K.mul (om K r) (om K r)))
        (K.mul (s1 K c1 c2 m) (K.mul r (om K r)))) (K.mul c2 (K.mul r (K.add K.one r)))))
      (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (fun k => x (m + k)) n)) := by
  have hm := cast_nn K O h01 m
  have hp := pow_nn K O r h0 h01 m
  have hs0 : O.le K.zero (s0 K c0 c1 c2 m) := by
    have a := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hc0 (O.mul_nonneg _ _ hc1 hm)) (O.mul_nonneg _ _ hc2 (O.mul_nonneg _ _ hm hm))
    have z : K.add (K.add K.zero K.zero) K.zero = K.zero := by lib_ring
    exact le_congr K O z rfl a
  have hs1 : O.le K.zero (s1 K c1 c2 m) := by
    have a := O.add_le_add _ _ _ _ hc1 (O.mul_nonneg _ _ (le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hc2 hc2)) hm)
    have z : K.add K.zero K.zero = K.zero := by lib_ring
    exact le_congr K O z rfl a
  have h' : ∀ k, Bnd K O (wt K (K.mul (LibRing.pw K r m) (s0 K c0 c1 c2 m)) (K.mul (LibRing.pw K r m) (s1 K c1 c2 m))
      (K.mul (LibRing.pw K r m) c2) r k) (x (m + k)) := fun k => by
    rw [← wt_scale, ← wt_shift]; exact h k
  have hd := poly_dom K O _ _ _ r (fun k => x (m + k)) (O.mul_nonneg _ _ hp hs0) (O.mul_nonneg _ _ hp hs1)
    (O.mul_nonneg _ _ hp hc2) h0 h1 h01 h' n
  have e : K.add (K.add (K.mul (K.mul (LibRing.pw K r m) (s0 K c0 c1 c2 m)) (K.mul (om K r) (om K r)))
        (K.mul (K.mul (LibRing.pw K r m) (s1 K c1 c2 m)) (K.mul r (om K r))))
        (K.mul (K.mul (LibRing.pw K r m) c2) (K.mul r (K.add K.one r)))
      = K.mul (LibRing.pw K r m) (K.add (K.add (K.mul (s0 K c0 c1 c2 m) (K.mul (om K r) (om K r)))
        (K.mul (s1 K c1 c2 m) (K.mul r (om K r)))) (K.mul c2 (K.mul r (K.add K.one r)))) := by lib_ring
  rw [e] at hd
  exact hd

/-- **Head and tail.** -/
theorem head_tail (r : R) (x : Nat → R) (m n : Nat) (β γ : R)
    (hh : Bnd K O β (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K x m)))
    (ht : Bnd K O γ (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (fun k => x (m + k)) n))) :
    Bnd K O (K.add β γ) (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K x (m + n))) := by
  rw [sN_split]
  have e : K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (K.add (sN K x m) (sN K (fun k => x (m + k)) n))
      = K.add (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K x m))
          (K.mul (K.mul (om K r) (K.mul (om K r) (om K r))) (sN K (fun k => x (m + k)) n)) := by lib_ring
  rw [e]; exact bnd_add K O hh ht
end

open LibRat LibRatORing in
theorem qshift_dom (c0 c1 c2 r : Q) (x : Nat → Q) (m : Nat) (hc0 : ratO.le ratR.zero c0) (hc1 : ratO.le ratR.zero c1)
    (hc2 : ratO.le ratR.zero c2) (h0 : ratO.le ratR.zero r) (h1 : ratO.le r ratR.one)
    (h : ∀ k, Bnd ratR ratO (wt ratR c0 c1 c2 r (m + k)) (x (m + k))) (n : Nat) :
    Bnd ratR ratO (ratR.mul (LibRing.pw ratR r m) (ratR.add (ratR.add (ratR.mul (s0 ratR c0 c1 c2 m) (ratR.mul (om ratR r) (om ratR r)))
        (ratR.mul (s1 ratR c1 c2 m) (ratR.mul r (om ratR r)))) (ratR.mul c2 (ratR.mul r (ratR.add ratR.one r)))))
      (ratR.mul (ratR.mul (om ratR r) (ratR.mul (om ratR r) (om ratR r))) (sN ratR (fun k => x (m + k)) n)) :=
  shift_dom ratR ratO c0 c1 c2 r x m hc0 hc1 hc2 h0 h1 LibQBnd.q01 h n

end LibORingShift

#print axioms LibORingShift.castN_add'
#print axioms LibORingShift.pw_add'
#print axioms LibORingShift.wt_shift
#print axioms LibORingShift.sN_split
#print axioms LibORingShift.wt_scale
#print axioms LibORingShift.shift_dom
#print axioms LibORingShift.head_tail
#print axioms LibORingShift.qshift_dom

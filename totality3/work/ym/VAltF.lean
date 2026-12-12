/-
  ym/VAltF — T45, G56e-4b5f (a), large L: the folded sums of VXL as alternating sums, for any summand f(d):
      Σ_{k ≤ L} [f(|2k − L|) − f(|2k − L − 1|)] = (−1)^L·(2·Alt_{L+1}(f) − f(0)) − f(L+1)        (fold_alt)
  (via T_f(L) = Σ_{k ≤ L} f(|2k − L|), T_f(L+2) = T_f(L) + 2 f(L+2)).  f = Z^{d²} gives α_L, f = −d² Z^{d²} gives β_L.
  Lean 4 core only, no axioms.
-/
import ym.VXL
import ym.VSum
import ym.ThetaDup4
import ym.BooleAlt

namespace VAltF

open DetChain SU2Char

variable {R : Type} (K : CRing R)

def T (f : Nat → R) (L : Nat) : R := QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) L)) (L + 1)

theorem sum_T (f : Nat → R) (L : Nat) :
    QBinom.sumN K (fun k => K.add (f (CgSplit.dist (2 * k) L)) (K.neg (f (CgSplit.dist (2 * k) (L + 1))))) (L + 1)
      = K.add (K.add (T K f L) (K.neg (T K f (L + 1)))) (f (L + 1)) := by
  unfold T
  rw [QBinom.sumN_add, VSum.neg_sum]
  have e : QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) (L + 1))) (L + 1 + 1)
      = K.add (QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) (L + 1))) (L + 1)) (f (L + 1)) := by
    show K.add _ (f (CgSplit.dist (2 * (L + 1)) (L + 1))) = _
    rw [show 2 * (L + 1) = (L + 1) + (L + 1) by lib_nat, ThetaDup4.dist_right]
  rw [e]
  generalize QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) L)) (L + 1) = a
  generalize QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) (L + 1))) (L + 1) = b
  generalize f (L + 1) = p
  lib_ring

theorem T_two (f : Nat → R) (L : Nat) : T K f (L + 2) = K.add (T K f L) (K.add (f (L + 2)) (f (L + 2))) := by
  unfold T
  rw [show L + 2 + 1 = (L + 2) + 1 from rfl, QBinom.sumN_shift]
  have last : QBinom.sumN K (fun k => f (CgSplit.dist (2 * (k + 1)) (L + 2))) (L + 2)
      = K.add (QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) L)) (L + 1)) (f (L + 2)) := by
    show K.add _ (f (CgSplit.dist (2 * (L + 1 + 1)) (L + 2))) = _
    rw [show 2 * (L + 1 + 1) = (L + 2) + (L + 2) by lib_nat, ThetaDup4.dist_right]
    rfl
  rw [last]
  show K.add (f (L + 2)) (K.add _ _) = _
  generalize QBinom.sumN K (fun k => f (CgSplit.dist (2 * k) L)) (L + 1) = a
  generalize f (L + 2) = p
  lib_ring

theorem S_eq (f : Nat → R) : ∀ L,
    K.add (T K f L) (K.neg (T K f (L + 1)))
      = K.add (K.mul (AltSplit.sgn K L) (K.add (K.add (BooleAlt.alt K f (L + 1)) (BooleAlt.alt K f (L + 1))) (K.neg (f 0))))
          (K.neg (K.add (f (L + 1)) (f (L + 1))))
  | 0 => by
    have s0 : AltSplit.sgn K 0 = K.one := rfl
    show K.add (K.add K.zero (f 0)) (K.neg (K.add (K.add K.zero (f 1)) (f 1)))
      = K.add (K.mul (AltSplit.sgn K 0) (K.add (K.add (K.add K.zero (K.mul (AltSplit.sgn K 0) (f 0)))
          (K.add K.zero (K.mul (AltSplit.sgn K 0) (f 0)))) (K.neg (f 0)))) (K.neg (K.add (f 1) (f 1)))
    rw [s0]
    generalize f 0 = a; generalize f 1 = b
    lib_ring
  | L + 1 => by
    have ih := S_eq f L
    have hT := T_two K f L
    have ha : BooleAlt.alt K f (L + 1 + 1)
        = K.add (BooleAlt.alt K f (L + 1)) (K.mul (AltSplit.sgn K (L + 1)) (f (L + 1))) := rfl
    have e := AltSplit.sgn_sq K L
    rw [ha, AltSplit.sgn_succ, show L + 1 + 1 = L + 2 from rfl, hT]
    generalize AltSplit.sgn K L = σ at ih e ⊢
    generalize BooleAlt.alt K f (L + 1) = a at ih ⊢
    generalize T K f L = t0 at ih ⊢
    generalize T K f (L + 1) = t1 at ih ⊢
    generalize f (L + 1) = p1 at ih ⊢
    generalize f (L + 2) = p2
    generalize f 0 = c at ih ⊢
    have h1 : t1 = K.add (K.add t0 (K.neg (K.mul σ (K.add (K.add a a) (K.neg c))))) (K.add p1 p1) := by
      rw [show t1 = K.add t0 (K.neg (K.add t0 (K.neg t1))) by lib_ring, ih]; lib_ring
    rw [h1]
    have key : K.add (K.mul (K.neg σ) (K.add (K.add (K.add a (K.mul (K.neg σ) p1)) (K.add a (K.mul (K.neg σ) p1))) (K.neg c)))
          (K.neg (K.add p2 p2))
        = K.add (K.add (K.neg (K.mul σ (K.add (K.add a a) (K.neg c)))) (K.mul (K.mul σ σ) (K.add p1 p1))) (K.neg (K.add p2 p2)) := by
      lib_ring
    rw [key, e]
    lib_ring

/-- **the folded difference sum as an alternating sum** -/
theorem fold_alt (f : Nat → R) (L : Nat) :
    QBinom.sumN K (fun k => K.add (f (CgSplit.dist (2 * k) L)) (K.neg (f (CgSplit.dist (2 * k) (L + 1))))) (L + 1)
      = K.add (K.mul (AltSplit.sgn K L) (K.add (K.add (BooleAlt.alt K f (L + 1)) (BooleAlt.alt K f (L + 1))) (K.neg (f 0))))
          (K.neg (f (L + 1))) := by
  rw [sum_T, S_eq]
  lib_ring

/-- **one Boole step**: the folded difference sum is −(−1)^L·Alt_{L+1}(Δf) -/
theorem fold_dlt (f : Nat → R) (L : Nat) :
    QBinom.sumN K (fun k => K.add (f (CgSplit.dist (2 * k) L)) (K.neg (f (CgSplit.dist (2 * k) (L + 1))))) (L + 1)
      = K.neg (K.mul (AltSplit.sgn K L) (BooleAlt.alt K (BooleAlt.dlt K f) (L + 1))) := by
  rw [fold_alt]
  have t := BooleAlt.two_alt K f (L + 1)
  rw [AltSplit.sgn_succ] at t
  have e := AltSplit.sgn_sq K L
  generalize AltSplit.sgn K L = σ at t e ⊢
  generalize BooleAlt.alt K f (L + 1) = A at t ⊢
  generalize BooleAlt.alt K (BooleAlt.dlt K f) (L + 1) = B at t ⊢
  generalize f (L + 1) = p at t ⊢
  generalize f 0 = c at t ⊢
  have hA : K.add A A = K.add (K.add c (K.mul σ p)) (K.neg B) := by
    rw [show K.add A A = K.mul (K.add K.one K.one) A by lib_ring, t]
    lib_ring
  rw [hA, show K.add (K.mul σ (K.add (K.add (K.add c (K.mul σ p)) (K.neg B)) (K.neg c))) (K.neg p)
      = K.add (K.mul (K.mul σ σ) p) (K.add (K.neg (K.mul σ B)) (K.neg p)) by lib_ring, e]
  lib_ring

/-- **reversal**: if g i = h j whenever i + j = L, then (−1)^L·Alt_{L+1}(g) = Alt_{L+1}(h) -/
theorem sq_cancel (a b x : R) (e : K.mul a a = K.one) : K.mul (K.mul a b) (K.mul a x) = K.mul b x := by
  rw [show K.mul (K.mul a b) (K.mul a x) = K.mul (K.mul a a) (K.mul b x) by lib_ring, e]
  lib_ring

theorem alt_rev (g h : Nat → R) (L : Nat) (hr : ∀ i j, i + j = L → g i = h j) :
    K.mul (AltSplit.sgn K L) (BooleAlt.alt K g (L + 1)) = BooleAlt.alt K h (L + 1) := by
  unfold BooleAlt.alt
  rw [← QBinom.sumN_mul]
  apply ThetaDup4.sumN_rev
  intro i j hij
  have hL : i + j = L := Nat.succ.inj (show i + j + 1 = L + 1 from hij)
  show K.mul (AltSplit.sgn K L) (K.mul (AltSplit.sgn K i) (g i)) = K.mul (AltSplit.sgn K j) (h j)
  rw [hr i j hL, ← hL, AltSplit.sgn_add]
  exact sq_cancel K _ _ _ (AltSplit.sgn_sq K i)

end VAltF

#print axioms VAltF.sum_T
#print axioms VAltF.T_two
#print axioms VAltF.S_eq
#print axioms VAltF.fold_alt
#print axioms VAltF.fold_dlt
#print axioms VAltF.sq_cancel
#print axioms VAltF.alt_rev

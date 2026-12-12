/-
  ns/CastZAdd.lean — T37 cycle 1063 (goal G656b, piece iii): the integer cast into a commutative ring is additive, and
  integer triads satisfy the triangle inequality for |k|².
    castZ_sNN     castZ (m ⊖ n) = castN m − castN n        (subNatNat)
    castZ_add     castZ (a + b) = castZ a + castZ b
    castZ_neg     castZ (−a) = −castZ a
    tri_sq        k_r = −(k_p + k_q) (integer triad, componentwise) ⇒ |k_r|² ≤ 2|k_p|² + 2|k_q|² (ring vectors)
  (witness |k_p − k_q|²). This supplies the hypothesis of ForceSobW.total_sobW for W = |k|².

  Lean 4 core plus lib/IntRing (subNatNat lemmas), ns/RatModel (cast_add), ns/NormCompare (kvec), lib/RingTac.
-/
import lib.IntRing
import ns.NormCompare
import ns.TriadSparse

namespace CastZAdd
open DetChain NSChain LibRing DyadicLarge FourierGalerkin LibInt NormCompare CubeCount

section Gen
variable {R : Type} (K : CRing R)

theorem castZ_sNN (m n : Nat) : castZ K (Int.subNatNat m n) = K.add (castN K m) (K.neg (castN K n)) := by
  cases Nat.lt_or_ge m n with
  | inr hge =>
    have ⟨d, hd⟩ := LibGcd.le_dest hge
    rw [hd, show Int.subNatNat (n + d) n = Int.subNatNat (d + n) (0 + n) by rw [Nat.add_comm n d, Nat.zero_add],
      sNN_add_k, sNN_zero]
    show castN K d = K.add (castN K (n + d)) (K.neg (castN K n))
    rw [RatModel.cast_add K n d]; lib_ring
  | inl hlt =>
    have ⟨d, hd⟩ := LibGcd.le_dest (Nat.succ_le_of_lt hlt)
    rw [hd, show Int.subNatNat m (m + 1 + d) = Int.subNatNat (0 + m) ((d + 1) + m) by
      rw [Nat.zero_add, show m + 1 + d = (d + 1) + m by lib_nat], sNN_add_k, sNN_zero_left]
    show K.neg (castN K (d + 1)) = K.add (castN K m) (K.neg (castN K (m + 1 + d)))
    rw [show m + 1 + d = m + (d + 1) by lib_nat, RatModel.cast_add K m (d + 1)]; lib_ring

theorem castZ_add (a b : Int) : castZ K (a + b) = K.add (castZ K a) (castZ K b) := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => show castN K (m + n) = K.add (castN K m) (castN K n); exact RatModel.cast_add K m n
    | negSucc n =>
      show castZ K (Int.subNatNat m (n + 1)) = K.add (castN K m) (K.neg (castN K (n + 1)))
      exact castZ_sNN K m (n + 1)
  | negSucc m => cases b with
    | ofNat n =>
      show castZ K (Int.subNatNat n (m + 1)) = K.add (K.neg (castN K (m + 1))) (castN K n)
      rw [castZ_sNN]; lib_ring
    | negSucc n =>
      show K.neg (castN K (m + n + 1 + 1)) = K.add (K.neg (castN K (m + 1))) (K.neg (castN K (n + 1)))
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by lib_nat, RatModel.cast_add K (m + 1) (n + 1)]; lib_ring

theorem castZ_neg (a : Int) : castZ K (-a) = K.neg (castZ K a) := by
  have h := castZ_add K a (-a)
  rw [show a + -a = 0 by lib_int] at h
  have h0 : castZ K 0 = K.zero := rfl
  rw [h0] at h
  calc castZ K (-a) = K.add (K.add (castZ K a) (castZ K (-a))) (K.neg (castZ K a)) := by lib_ring
    _ = K.neg (castZ K a) := by rw [← h]; lib_ring

theorem comp_neg (x y z : Int) (h : x + y + z = 0) : castZ K z = K.neg (K.add (castZ K x) (castZ K y)) := by
  have e : z = -(x + y) := by
    have : z = (x + y + z) + (-(x + y)) := by lib_int
    rw [this, h]; lib_int
  rw [e, castZ_neg, castZ_add]

variable (P : Cone K)

/-- integer triad k_p + k_q + k_r = 0 ⇒ |k_r|² ≤ 2|k_p|² + 2|k_q|² -/
theorem tri_sq (kp kq kr : Mode) (h : TriadSparse.tadd (TriadSparse.tadd kp kq) kr = TriadSparse.zero3) :
    Le K P (dot3 K (kvec K kr) (kvec K kr))
      (K.add (K.add (dot3 K (kvec K kp) (kvec K kp)) (dot3 K (kvec K kp) (kvec K kp)))
        (K.add (dot3 K (kvec K kq) (kvec K kq)) (dot3 K (kvec K kq) (kvec K kq)))) := by
  have h1 : kp.1 + kq.1 + kr.1 = 0 := congrArg Prod.fst h
  have h2 : kp.2.1 + kq.2.1 + kr.2.1 = 0 := congrArg (fun t => t.2.1) h
  have h3 : kp.2.2 + kq.2.2 + kr.2.2 = 0 := congrArg (fun t => t.2.2) h
  have e1 := comp_neg K _ _ _ h1
  have e2 := comp_neg K _ _ _ h2
  have e3 := comp_neg K _ _ _ h3
  refine ⟨K.add (K.add (K.mul (K.add (castZ K kp.1) (K.neg (castZ K kq.1))) (K.add (castZ K kp.1) (K.neg (castZ K kq.1))))
      (K.mul (K.add (castZ K kp.2.1) (K.neg (castZ K kq.2.1))) (K.add (castZ K kp.2.1) (K.neg (castZ K kq.2.1)))))
      (K.mul (K.add (castZ K kp.2.2) (K.neg (castZ K kq.2.2))) (K.add (castZ K kp.2.2) (K.neg (castZ K kq.2.2)))),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _), ?_⟩
  show K.add (K.add (K.add (K.mul (castZ K kr.1) (castZ K kr.1)) (K.mul (castZ K kr.2.1) (castZ K kr.2.1)))
      (K.mul (castZ K kr.2.2) (castZ K kr.2.2))) _ = _
  rw [e1, e2, e3]
  show _ = K.add (K.add (K.add (K.add (K.mul (castZ K kp.1) (castZ K kp.1)) (K.mul (castZ K kp.2.1) (castZ K kp.2.1)))
      (K.mul (castZ K kp.2.2) (castZ K kp.2.2))) (K.add (K.add (K.mul (castZ K kp.1) (castZ K kp.1)) (K.mul (castZ K kp.2.1) (castZ K kp.2.1)))
      (K.mul (castZ K kp.2.2) (castZ K kp.2.2))))
    (K.add (K.add (K.add (K.mul (castZ K kq.1) (castZ K kq.1)) (K.mul (castZ K kq.2.1) (castZ K kq.2.1)))
      (K.mul (castZ K kq.2.2) (castZ K kq.2.2))) (K.add (K.add (K.mul (castZ K kq.1) (castZ K kq.1)) (K.mul (castZ K kq.2.1) (castZ K kq.2.1)))
      (K.mul (castZ K kq.2.2) (castZ K kq.2.2))))
  lib_ring

/-- the hypothesis of ForceSobW.total_sobW for W = |k|² and the integer triad indicator -/
theorem delta_tri {I : Type} (kz : I → Mode) (p q r : I) :
    Le K P (K.mul (TriadSparse.delta K kz p q r) (dot3 K (kvec K (kz r)) (kvec K (kz r))))
      (K.mul (TriadSparse.delta K kz p q r) (K.add (K.add (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (kvec K (kz p)) (kvec K (kz p))))
        (K.add (dot3 K (kvec K (kz q)) (kvec K (kz q))) (dot3 K (kvec K (kz q)) (kvec K (kz q)))))) := by
  show Le K P (K.mul (cond (decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3)) K.one K.zero) _)
    (K.mul (cond (decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3)) K.one K.zero) _)
  cases hd : decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3) with
  | false => exact ⟨K.zero, P.nn_zero, by show K.add (K.mul K.zero _) K.zero = K.mul K.zero _; lib_ring⟩
  | true =>
    have t := tri_sq K P (kz p) (kz q) (kz r) (of_decide_eq_true hd)
    have m := le_mul_nn K P K.one _ _ (RatModel.nn_one' K P) t
    exact m

end Gen

end CastZAdd

#print axioms CastZAdd.castZ_sNN
#print axioms CastZAdd.castZ_add
#print axioms CastZAdd.castZ_neg
#print axioms CastZAdd.comp_neg
#print axioms CastZAdd.tri_sq
#print axioms CastZAdd.delta_tri

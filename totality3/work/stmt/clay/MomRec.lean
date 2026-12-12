/-
  stmt/clay/MomRec — T45C-c2: the recurrence of the S^3 moments of the T45 statement (ym/YMOpen.momS3),
      momS3 (e0+2) e1 e2 e3 + momS3 e0 (e1+2) e2 e3 + momS3 e0 e1 (e2+2) e3 + momS3 e0 e1 e2 (e3+2) = momS3 e0 e1 e2 e3
  (mom_rec): integrating (a² + b² + c² + d²) x^e over the sphere gives the integral of x^e.  With h_i = e_i/2 and
  K = Σ h_i the even moments are Π (2h_i − 1)!! / (4·6···(2K+2)); the four numerators add to (2K + 4) Π (2h_i − 1)!!,
  which cancels the new factor 2K + 4 of the denominator.  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarSU2
import stmt.clay.AltFact
import stmt.clay.Normalize

namespace Open.YangMillsC.MomRec

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.AltFact Open.YangMillsC.Normalize

theorem sa (a : Nat) : ∀ b, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (sa a b)

/-- denF K ≥ 1 -/
theorem den_succ : ∀ K, ∃ m, denF K = m + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨m, hm⟩ := den_succ k
    exact ⟨(2 * k + 4) * m + (2 * k + 3), by show (2 * k + 4) * denF k = _; rw [hm]; rfl⟩

theorem den_ne (K : Nat) : qN (denF K) ≠ zeroQ := by
  obtain ⟨m, hm⟩ := den_succ K
  rw [hm]; exact qN_ne m

theorem q24_ne (K : Nat) : qN (2 * K + 4) ≠ zeroQ := qN_ne (2 * K + 3)

theorem inv_split (A P D : Q) (hA : A ≠ zeroQ) (hD : D ≠ zeroQ) :
    ratR.mul (ratR.mul A P) (invQ (ratR.mul A D)) = ratR.mul P (invQ D) := by
  have hAD : ratR.mul A D ≠ zeroQ := mul_ne hA hD
  have i1 := ratOF.mul_inv _ hAD
  have i2 := ratOF.mul_inv _ hD
  calc ratR.mul (ratR.mul A P) (invQ (ratR.mul A D))
      = ratR.mul (ratR.mul (ratR.mul A P) (ratOF.inv (ratR.mul A D))) (ratR.mul D (ratOF.inv D)) := by
        rw [i2]; show _ = ratR.mul (ratR.mul (ratR.mul A P) (invQ (ratR.mul A D))) ratR.one; lib_ring
    _ = ratR.mul (ratR.mul P (ratOF.inv D)) (ratR.mul (ratR.mul A D) (ratOF.inv (ratR.mul A D))) := by lib_ring
    _ = ratR.mul P (invQ D) := by rw [i1]; show ratR.mul (ratR.mul P (invQ D)) ratR.one = _; lib_ring

theorem q2 : qN 2 = ratR.add ratR.one ratR.one := by
  rw [show (2 : Nat) = 1 + 1 from rfl, qN_succ, show (1 : Nat) = 0 + 1 from rfl, qN_succ, qN_zero]; lib_ring

theorem qodd (h : Nat) : qN (2 * h + 1) = ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (qN h)) ratR.one := by
  rw [qN_succ, qN_mul, q2]

theorem q24 (K : Nat) : qN (2 * K + 4) =
    ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (qN K)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := by
  rw [show 2 * K + 4 = 2 * K + 2 + 2 from rfl, qN_add, qN_add, qN_mul, q2]
  lib_ring

/-- the even case, in terms of the halves -/
theorem rec_even (h0 h1 h2 h3 : Nat) :
    ratR.add (ratR.add (ratR.mul (qN (oddF (h0 + 1) * oddF h1 * oddF h2 * oddF h3)) (invQ (qN (denF ((h0 + 1) + h1 + h2 + h3)))))
        (ratR.mul (qN (oddF h0 * oddF (h1 + 1) * oddF h2 * oddF h3)) (invQ (qN (denF (h0 + (h1 + 1) + h2 + h3))))))
      (ratR.add (ratR.mul (qN (oddF h0 * oddF h1 * oddF (h2 + 1) * oddF h3)) (invQ (qN (denF (h0 + h1 + (h2 + 1) + h3)))))
        (ratR.mul (qN (oddF h0 * oddF h1 * oddF h2 * oddF (h3 + 1))) (invQ (qN (denF (h0 + h1 + h2 + (h3 + 1)))))))
    = (ratR.mul (qN (oddF h0 * oddF h1 * oddF h2 * oddF h3)) (invQ (qN (denF (h0 + h1 + h2 + h3))))) := by
  have e0 : (h0 + 1) + h1 + h2 + h3 = (h0 + h1 + h2 + h3) + 1 := by rw [sa h0 h1, sa, sa]
  have e1 : h0 + (h1 + 1) + h2 + h3 = (h0 + h1 + h2 + h3) + 1 := by
    show (h0 + h1 + 1) + h2 + h3 = _; rw [sa, sa]
  have e2 : h0 + h1 + (h2 + 1) + h3 = (h0 + h1 + h2 + h3) + 1 := by
    show (h0 + h1 + h2 + 1) + h3 = _; rw [sa]
  have e3 : h0 + h1 + h2 + (h3 + 1) = (h0 + h1 + h2 + h3) + 1 := rfl
  rw [e0, e1, e2, e3]
  have hq : qN (h0 + h1 + h2 + h3) = ratR.add (ratR.add (ratR.add (qN h0) (qN h1)) (qN h2)) (qN h3) := by
    rw [qN_add, qN_add, qN_add]
  generalize hK : h0 + h1 + h2 + h3 = K at hq ⊢
  have dK : denF (K + 1) = (2 * K + 4) * denF K := rfl
  have o0 : oddF (h0 + 1) = (2 * h0 + 1) * oddF h0 := rfl
  have o1 : oddF (h1 + 1) = (2 * h1 + 1) * oddF h1 := rfl
  have o2 : oddF (h2 + 1) = (2 * h2 + 1) * oddF h2 := rfl
  have o3 : oddF (h3 + 1) = (2 * h3 + 1) * oddF h3 := rfl
  rw [dK, o0, o1, o2, o3]
  calc _ = ratR.mul (ratR.mul (qN (2 * K + 4)) (qN (oddF h0 * oddF h1 * oddF h2 * oddF h3)))
        (invQ (ratR.mul (qN (2 * K + 4)) (qN (denF K)))) := by
        repeat rw [qN_mul]
        rw [qodd, qodd, qodd, qodd, q24, hq]
        lib_ring
    _ = _ := inv_split _ _ _ (q24_ne K) (den_ne K)

/-- **the recurrence of the S^3 moments** -/
theorem mom_rec (e0 e1 e2 e3 : Nat) :
    addQ (addQ (momS3 (e0 + 2) e1 e2 e3) (momS3 e0 (e1 + 2) e2 e3))
      (addQ (momS3 e0 e1 (e2 + 2) e3) (momS3 e0 e1 e2 (e3 + 2))) = momS3 e0 e1 e2 e3 := by
  unfold momS3
  have r0 : evenB (e0 + 2) = evenB e0 := rfl
  have r1 : evenB (e1 + 2) = evenB e1 := rfl
  have r2 : evenB (e2 + 2) = evenB e2 := rfl
  have r3 : evenB (e3 + 2) = evenB e3 := rfl
  have s0 : halfN (e0 + 2) = halfN e0 + 1 := rfl
  have s1 : halfN (e1 + 2) = halfN e1 + 1 := rfl
  have s2 : halfN (e2 + 2) = halfN e2 + 1 := rfl
  have s3 : halfN (e3 + 2) = halfN e3 + 1 := rfl
  rw [r0, r1, r2, r3, s0, s1, s2, s3]
  cases (evenB e0 && evenB e1 && evenB e2 && evenB e3) with
  | false =>
    show ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add ratR.zero ratR.zero) = ratR.zero
    lib_ring
  | true => exact rec_even (halfN e0) (halfN e1) (halfN e2) (halfN e3)

end Open.YangMillsC.MomRec

#print axioms Open.YangMillsC.MomRec.sa
#print axioms Open.YangMillsC.MomRec.den_succ
#print axioms Open.YangMillsC.MomRec.den_ne
#print axioms Open.YangMillsC.MomRec.q24_ne
#print axioms Open.YangMillsC.MomRec.inv_split
#print axioms Open.YangMillsC.MomRec.q2
#print axioms Open.YangMillsC.MomRec.qodd
#print axioms Open.YangMillsC.MomRec.q24
#print axioms Open.YangMillsC.MomRec.rec_even
#print axioms Open.YangMillsC.MomRec.mom_rec

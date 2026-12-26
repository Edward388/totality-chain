/-
  ym/PeakSU2 — T45, UV2 step (b): the peaked link weight for the Haar integral haarSU2 of SU(2) (stmt/clay/HaarSU2).
  The variable 0 of a matrix is x = Re U_00 = Re tr U / 2.
    xm j        the monomial x^j
    Fp n j      the polynomial (1+x)^n x^j
    haar_x      ∫ x^j = momS3 j 0 0 0
    mom_su2     these moments satisfy the hypotheses of ym/PeakMom
    haar_F      ∫ (1+x)^n x^j = B n j
    su2_step    **(n+3) ∫ (1+x)^(n+1) = (2n+3) ∫ (1+x)^n**
    su2_low     **2^n ≤ (n+1)² ∫ (1+x)^n**
  Lean 4 core only, no axioms.
-/
import ym.PeakMom
import ym.OneLink
import stmt.clay.HaarOKSU2
import stmt.clay.MomRec

namespace PeakSU2

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char

def zs : Nat → List Nat
  | 0 => []
  | j + 1 => 0 :: zs j

def xm (j : Nat) : MP := [(oneQ, zs j)]

/-- (1+x)^n x^j -/
def Fp : Nat → Nat → MP
  | 0, j => xm j
  | n + 1, j => mpAdd (Fp n j) (Fp n (j + 1))

theorem zs_mem : ∀ j v, v ∈ zs j → v = 0
  | 0, _, h => nomatch h
  | j + 1, v, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact zs_mem j v h'

theorem cnt0 : ∀ j, cntN 0 (zs j) = j
  | 0 => rfl
  | j + 1 => by
    show 1 + cntN 0 (zs j) = j + 1
    rw [cnt0 j]
    exact Nat.add_comm 1 j

theorem cntS (c : Nat) : ∀ j, cntN (c + 1) (zs j) = 0
  | 0 => rfl
  | j + 1 => by
    show 0 + cntN (c + 1) (zs j) = 0
    rw [cntS c j]

theorem evz (f g : Nat → Q) (e : f 0 = g 0) : ∀ j, evMono f (zs j) = evMono g (zs j)
  | 0 => rfl
  | j + 1 => by
    show mulQ (f 0) (evMono f (zs j)) = mulQ (g 0) (evMono g (zs j))
    rw [e, evz f g e j]

theorem vl_xm (j : Nat) : MPIdent.VarsLt 4 (xm j) := fun t ht v hv => by
  cases ht with
  | head =>
    rw [zs_mem j v hv]
    decide
  | tail _ h' => nomatch h'

/-- **∫ x^j** -/
theorem haar_x (j : Nat) : haarSU2 (xm j) = momS3 j 0 0 0 := by
  show momP (subst quatSub (xm j)) = _
  rw [MPIdent.momP_peq (subst quatSub (xm j)) (xm j) (MPIdent.vl_subst MPIdent.vl_quat _) (vl_xm j) (fun ρ => by
    rw [evP_subst]
    show addQ (mulQ oneQ (evMono (fun v => evP ρ (quatSub v)) (zs j))) zeroQ = addQ (mulQ oneQ (evMono ρ (zs j))) zeroQ
    rw [evz (fun v => evP ρ (quatSub v)) ρ (evP_V ρ 0) j])]
  show addQ (mulQ oneQ (momS3 (cntN 0 (zs j)) (cntN 1 (zs j)) (cntN 2 (zs j)) (cntN 3 (zs j)))) zeroQ = _
  rw [cnt0, cntS 0, cntS 1, cntS 2]
  show ratR.add (ratR.mul ratR.one _) ratR.zero = _
  generalize momS3 j 0 0 0 = x
  lib_ring

theorem half_ev : ∀ j, evenB j = true → 2 * halfN j = j
  | 0, _ => rfl
  | 1, h => Bool.noConfusion h
  | j + 2, h => by
    show 2 * (halfN j + 1) = j + 2
    rw [show 2 * (halfN j + 1) = 2 * halfN j + 2 by lib_nat, half_ev j h]

def bs (j : Nat) : Q := momS3 j 0 0 0

/-- (j+4) b (j+2) = (j+1) b j -/
theorem bs_step (j : Nat) : ratR.mul (qN (j + 4)) (bs (j + 2)) = ratR.mul (qN (j + 1)) (bs j) := by
  unfold bs momS3
  rw [show evenB (j + 2) = evenB j from rfl, show halfN (j + 2) = halfN j + 1 from rfl]
  cases e : evenB j with
  | false =>
    show ratR.mul _ ratR.zero = ratR.mul _ ratR.zero
    lib_ring
  | true =>
    have hj := half_ev j e
    generalize halfN j = k at hj ⊢
    rw [← hj]
    show ratR.mul (qN (2 * k + 4)) (ratR.mul (qN (oddF (k + 1) * oddF 0 * oddF 0 * oddF 0)) (invQ (qN (denF (k + 1 + 0 + 0 + 0)))))
      = ratR.mul (qN (2 * k + 1)) (ratR.mul (qN (oddF k * oddF 0 * oddF 0 * oddF 0)) (invQ (qN (denF (k + 0 + 0 + 0)))))
    have a : ratR.mul (ratR.mul (qN (2 * k + 4)) (qN (oddF (k + 1) * oddF 0 * oddF 0 * oddF 0))) (invQ (ratR.mul (qN (2 * k + 4)) (qN (denF k))))
        = ratR.mul (qN (oddF (k + 1) * oddF 0 * oddF 0 * oddF 0)) (invQ (qN (denF k))) :=
      MomRec.inv_split _ _ _ (MomRec.q24_ne k) (MomRec.den_ne k)
    rw [show denF (k + 1 + 0 + 0 + 0) = (2 * k + 4) * denF k from rfl, show denF (k + 0 + 0 + 0) = denF k from rfl, qN_mul (2 * k + 4),
      show oddF (k + 1) * oddF 0 * oddF 0 * oddF 0 = (2 * k + 1) * (oddF k * oddF 0 * oddF 0 * oddF 0) by
        show (2 * k + 1) * oddF k * 1 * 1 * 1 = (2 * k + 1) * (oddF k * 1 * 1 * 1)
        lib_nat] at *
    rw [qN_mul (2 * k + 1)] at a ⊢
    generalize invQ (ratR.mul (qN (2 * k + 4)) (qN (denF k))) = u at a ⊢
    generalize invQ (qN (denF k)) = v at a ⊢
    generalize qN (oddF k * oddF 0 * oddF 0 * oddF 0) = p at a ⊢
    generalize qN (2 * k + 4) = q at a ⊢
    generalize qN (2 * k + 1) = r at a ⊢
    refine Eq.trans (b := ratR.mul (ratR.mul q (ratR.mul r p)) u) (by lib_ring) (a.trans (by lib_ring))

/-- **the moments of x on SU(2)** -/
theorem mom_su2 : PeakMom.Mom ratR bs := by
  refine ⟨rfl, fun j => ?_⟩
  have e := bs_step j
  rw [HaarPos.cN_q, HaarPos.cN_q]
  rw [show j + 4 = j + 1 + 3 from rfl, qN_add (j + 1) 3] at e
  generalize bs (j + 2) = y at e ⊢
  generalize bs j = x at e ⊢
  generalize qN (j + 1) = m at e ⊢
  generalize qN 3 = c at e ⊢
  refine Eq.trans (b := ratR.add (ratR.mul m x) (ratR.neg (ratR.mul m y))) (by lib_ring) ?_
  rw [← e]
  lib_ring

/-- **∫ (1+x)^n x^j** -/
theorem haar_F : ∀ n j, haarSU2 (Fp n j) = PeakMom.B ratR bs n j
  | 0, j => haar_x j
  | n + 1, j => by
    show haarSU2 (mpAdd (Fp n j) (Fp n (j + 1))) = ratR.add (PeakMom.B ratR bs n j) (PeakMom.B ratR bs n (j + 1))
    rw [HaarLin.haar_add, haar_F n j, haar_F n (j + 1)]
    rfl

theorem ev_F (ρ : Nat → Q) : ∀ n j, evP ρ (Fp n j) = ratR.mul (pwR ratR (ratR.add ratR.one (ρ 0)) n) (evMono ρ (zs j))
  | 0, j => by
    show ratR.add (ratR.mul ratR.one (evMono ρ (zs j))) ratR.zero = ratR.mul ratR.one _
    lib_ring
  | n + 1, j => by
    show evP ρ (mpAdd (Fp n j) (Fp n (j + 1))) = ratR.mul (ratR.mul (pwR ratR (ratR.add ratR.one (ρ 0)) n) (ratR.add ratR.one (ρ 0))) _
    rw [evP_add, ev_F ρ n j, ev_F ρ n (j + 1)]
    show ratR.add (ratR.mul _ (evMono ρ (zs j))) (ratR.mul _ (ratR.mul (ρ 0) (evMono ρ (zs j)))) = _
    lib_ring

theorem only_F : ∀ n j, OnlyX 2 (Fp n j)
  | 0, j => fun t ht v hv => by
    cases ht with
    | head =>
      rw [zs_mem j v hv]
      rfl
    | tail _ h' => nomatch h'
  | n + 1, j => fun t ht v hv => by
    cases MPIdent.mem_app_or ht with
    | inl a => exact only_F n j t a v hv
    | inr a => exact only_F n (j + 1) t a v hv

/-- **the ratio of consecutive peaked integrals** -/
theorem su2_step (n : Nat) : ratR.mul (qN (n + 3)) (haarSU2 (Fp (n + 1) 0)) = ratR.mul (qN (2 * n + 3)) (haarSU2 (Fp n 0)) := by
  rw [haar_F, haar_F, ← HaarPos.cN_q, ← HaarPos.cN_q]
  exact PeakMom.peak_step ratR bs mom_su2 n

/-- **the lower bound of the peaked integral** -/
theorem su2_low (n : Nat) : ratO.le (qN (2 ^ n)) (ratR.mul (qN ((n + 1) * (n + 1))) (haarSU2 (Fp n 0))) := by
  have h := (PeakMom.peak_low ratR ratO one_nn HaarGenS.one_ne bs mom_su2 one_nn n).1
  rw [haar_F, ← HaarPos.cN_q, ← HaarPos.cN_q]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h
  show _ = ratR.mul _ ratR.one
  lib_ring

end PeakSU2

#print axioms PeakSU2.haar_x
#print axioms PeakSU2.mom_su2
#print axioms PeakSU2.haar_F
#print axioms PeakSU2.ev_F
#print axioms PeakSU2.su2_step
#print axioms PeakSU2.su2_low

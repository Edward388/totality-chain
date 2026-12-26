/-
  ym/WilPart — T45C, UV2 step (b): the truncated Wilson partition function of a finite box from below, by the peaked link weight.
    z_eq         (2m+2)! Z_n(β) is the box integral of n! E_n(β W), for every gauge group G
    cert_all     8 β Σ_p Σ_{l ∈ p} (1 − w_l) − β Σ_p (1 − w_p) is certified
    wil_low      **E_{2m+2}(β P − 32 β P c) M^(links) ≤ (2m+2)! Z_{2m+2}(β)** when ∫ w^(2k) = M, ∫ w^(2k) (1 − w) = c M, P the number of plaquettes
    wil_su2      **SU(2), k = j + 23: c = 3/(4k+6), so β P loses only the factor 1 − 96/(4k+6)**
    m_low        1 ≤ (2k+1)² M
  The bound holds at every β ≥ 0, every box and every truncation order.  Lean 4 core only, no axioms.
-/
import ym.LinkWSU2
import ym.GapWilson
import ym.ExpRat

namespace WilPart

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char LinkW PlaqAlg PlaqCert PlaqW LinkTri WilsonMatch

theorem fact_pos : ∀ n, ∃ m, factN n = m + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨m, e⟩ := fact_pos n
    refine ⟨n * m + n + m, ?_⟩
    show (n + 1) * factN n = _
    rw [e]
    lib_nat

theorem fact_ne (n : Nat) : qN (factN n) ≠ zeroQ := by
  obtain ⟨m, e⟩ := fact_pos n
  rw [e]
  exact qN_ne m

theorem memL_of (q : Nat × Nat × Nat × Nat) : ∀ l : List (Nat × Nat × Nat × Nat), q ∈ l → YMChain.memL q l
  | [], h => nomatch h
  | b :: l, h => by
    cases h with
    | head => exact Or.inl rfl
    | tail _ h' => exact Or.inr (memL_of q l h')

theorem ev_mpPow (ρ : Nat → Q) (W : MP) : ∀ j, evP ρ (mpPow W j) = pwR ratR (evP ρ W) j
  | 0 => evP_C ρ oneQ
  | j + 1 => by
    show evP ρ (mpMul (mpPow W j) W) = ratR.mul (pwR ratR (evP ρ W) j) (evP ρ W)
    rw [eM, ev_mpPow ρ W j]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h) (H0 : Nat) (β : Q)

/-- β W, W = Σ_p w_p -/
def Yc : MP := mpMul (mpC β) (wilsonSumG G H0)

/-- the j-th term of the truncated partition function -/
def zt (j : Nat) : Q := mulQ (qdiv (qpow β j) (qN (factN j))) (integG G h H0 (mpMul (mpC oneQ) (mpPow (wilsonSumG G H0) j)))

theorem zt_eq (j : Nat) : ratR.mul (qN (factN j)) (zt G h H0 β j) =
    (HaarGenE.haarGen G h hh (nLinks H0)).I (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) j) := by
  rw [(HaarGenE.haarGen G h hh (nLinks H0)).I_ext _ (mpMul (mpC (qpow β j)) (mpMul (mpC oneQ) (mpPow (wilsonSumG G H0) j))) (fun c => by
    rw [JensenHaar.ev_pw ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) c j]
    show pwR ratR (evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul (mpC β) (wilsonSumG G H0))) j
      = evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul (mpC (qpow β j)) (mpMul (mpC oneQ) (mpPow (wilsonSumG G H0) j)))
    rw [eM, eM, eM, evP_C, evP_C, evP_C, ev_mpPow, pwR_mul, ExpRat.qpow_pw]
    show _ = ratR.mul _ (ratR.mul ratR.one _)
    lib_ring)]
  have s := (HaarGenE.haarGen G h hh (nLinks H0)).I_smul (qpow β j) (mpMul (mpC oneQ) (mpPow (wilsonSumG G H0) j))
  refine Eq.trans ?_ s.symm
  unfold zt
  rw [HaarGenP.integG_eq]
  show ratR.mul (qN (factN j)) (ratR.mul (ratR.mul (qpow β j) (invQ (qN (factN j)))) (HaarGenP.integN G h (nLinks H0) _)) = ratR.mul _ (HaarGenP.integN G h (nLinks H0) _)
  have i : ratR.mul (qN (factN j)) (invQ (qN (factN j))) = ratR.one := mul_invQ _ (fact_ne j)
  generalize HaarGenP.integN G h (nLinks H0) (mpMul (mpC oneQ) (mpPow (wilsonSumG G H0) j)) = x
  generalize invQ (qN (factN j)) = v at i ⊢
  generalize qN (factN j) = f at i ⊢
  generalize qpow β j = b
  refine Eq.trans (b := ratR.mul (ratR.mul f v) (ratR.mul b x)) (by lib_ring) ?_
  rw [i]
  lib_ring

/-- **the truncated partition function as the integral of the truncated exponential** -/
theorem z_eq : ∀ n, (HaarGenE.haarGen G h hh (nLinks H0)).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n) =
    ratR.mul (qN (factN n)) (ZNG G h H0 β (mpC oneQ) n)
  | 0 => by
    have t := zt_eq G h hh H0 β 0
    show (HaarGenE.haarGen G h hh (nLinks H0)).I (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) 0) =
      ratR.mul (qN (factN 0)) (ratR.add ratR.zero (zt G h H0 β 0))
    rw [← t]
    lib_ring
  | n + 1 => by
    have t := zt_eq G h hh H0 β (n + 1)
    show (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).add
        (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) (n + 1))
        ((HaarGenE.haarGen G h hh (nLinks H0)).mul ((HaarGenE.haarGen G h hh (nLinks H0)).const (cN ratR (n + 1)))
          (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Yc G H0 β) n))) =
      ratR.mul (qN (factN (n + 1))) (ratR.add (ZNG G h H0 β (mpC oneQ) n) (zt G h H0 β (n + 1)))
    rw [(HaarGenE.haarGen G h hh (nLinks H0)).I_add, (HaarGenE.haarGen G h hh (nLinks H0)).I_smul, z_eq n, ← t,
      show factN (n + 1) = (n + 1) * factN n from rfl, qN_mul, HaarPos.cN_q]
    generalize zt G h H0 β (n + 1) = a
    generalize ZNG G h H0 β (mpC oneQ) n = b
    generalize qN (n + 1) = p
    generalize qN (factN n) = q
    lib_ring

/-! ## the action -/

def lks : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => []
  | q :: r => q.1 :: q.2.1 :: q.2.2.1 :: q.2.2.2 :: lks r

theorem lks_len : ∀ qs, (lks qs).length = 4 * qs.length
  | [] => rfl
  | q :: r => by
    show (lks r).length + 1 + 1 + 1 + 1 = 4 * (r.length + 1)
    rw [lks_len r]
    lib_nat

theorem lks_lt (n : Nat) : ∀ qs : List (Nat × Nat × Nat × Nat), (∀ q, q ∈ qs → q.1 < n ∧ q.2.1 < n ∧ q.2.2.1 < n ∧ q.2.2.2 < n) → ∀ l, l ∈ lks qs → l < n
  | [], _, _, h => nomatch h
  | q :: r, hq, l, h => by
    have a := hq q (List.Mem.head r)
    cases h with
    | head => exact a.1
    | tail _ h => cases h with
      | head => exact a.2.1
      | tail _ h => cases h with
        | head => exact a.2.2.1
        | tail _ h => cases h with
          | head => exact a.2.2.2
          | tail _ h => exact lks_lt n r (fun q' h' => hq q' (List.Mem.tail _ h')) l h

/-- β Σ_p (1 − w_p) -/
def Sc (N : Nat) : List (Nat × Nat × Nat × Nat) → MP
  | [] => []
  | q :: r => mpAdd (mpMul (mpC β) (mpSub (mpC ratR.one) (wM N q.1 q.2.1 q.2.2.1 q.2.2.2))) (Sc N r)

/-- Σ_p w_p -/
def sw (ρ : Nat → Q) (N : Nat) (qs : List (Nat × Nat × Nat × Nat)) : Q :=
  qs.foldr (fun q acc => ratR.add (evP ρ (wM N q.1 q.2.1 q.2.2.1 q.2.2.2)) acc) ratR.zero

theorem ev_Sc (ρ : Nat → Q) (N : Nat) : ∀ qs, evP ρ (Sc β N qs) = ratR.add (ratR.mul β (cN ratR qs.length)) (ratR.neg (ratR.mul β (sw ρ N qs)))
  | [] => by
    show ratR.zero = ratR.add (ratR.mul β ratR.zero) (ratR.neg (ratR.mul β ratR.zero))
    lib_ring
  | q :: r => by
    show evP ρ (mpAdd (mpMul (mpC β) (mpSub (mpC ratR.one) (wM N q.1 q.2.1 q.2.2.1 q.2.2.2))) (Sc β N r)) =
      ratR.add (ratR.mul β (ratR.add ratR.one (cN ratR r.length))) (ratR.neg (ratR.mul β (ratR.add (evP ρ (wM N q.1 q.2.1 q.2.2.1 q.2.2.2)) (sw ρ N r))))
    rw [eA, eM, eB, evP_C, evP_C, ev_Sc ρ N r]
    lib_ring

/-- 8 β -/
def b8 : Q := ratR.mul (four (ratR.add ratR.one ratR.one)) β

include hh in
/-- **the action against the links, over any list of plaquettes** -/
theorem cert_all (n : Nat) (hN : 0 < G.N) (hβ : ratO.le ratR.zero β) : ∀ qs : List (Nat × Nat × Nat × Nat),
    (∀ q, q ∈ qs → q.1 < n ∧ q.2.1 < n ∧ q.2.2.1 < n ∧ q.2.2.2 < n) →
    (HaarGenE.haarGen G h hh n).Cert ((HaarGenE.haarGen G h hh n).add (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (lks qs))
      ((HaarGenE.haarGen G h hh n).neg (Sc β G.N qs)))
  | [], _ => (HaarGenE.haarGen G h hh n).cert_ext ((HaarGenE.haarGen G h hh n).const ratR.zero) _ (fun c => by
      refine Eq.trans ?_ ((HaarGenE.haarGen G h hh n).ev_add (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (lks [])) ((HaarGenE.haarGen G h hh n).neg (Sc β G.N [])) c).symm
      have a1 := (HaarGenE.haarGen G h hh n).ev_neg (Sc β G.N []) c
      rw [a1]
      show (HaarGenE.haarGen G h hh n).ev ((HaarGenE.haarGen G h hh n).const ratR.zero) c
        = ratR.add ((HaarGenE.haarGen G h hh n).ev ((HaarGenE.haarGen G h hh n).const ratR.zero) c) (ratR.neg ratR.zero)
      rw [(HaarGenE.haarGen G h hh n).ev_const]
      lib_ring) ((HaarGenE.haarGen G h hh n).cert_const _ (ratO.le_refl _))
  | q :: r, hq => by
    have a := hq q (List.Mem.head r)
    have ih := cert_all n hN hβ r (fun q' h' => hq q' (List.Mem.tail _ h'))
    have t := tri_w G h hh n hN q.1 q.2.1 q.2.2.1 q.2.2.2 a.1 a.2.1 a.2.2.1 a.2.2.2
    refine (HaarGenE.haarGen G h hh n).cert_ext _ _ (fun c => ?_) ((HaarGenE.haarGen G h hh n).cert_add _ _
      ((HaarGenE.haarGen G h hh n).cert_mul _ _ ((HaarGenE.haarGen G h hh n).cert_const _ hβ) t) ih)
    have s1 : ∀ (l : Nat) (ls : List Nat), (HaarGenE.haarGen G h hh n).ev (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (l :: ls)) c
        = ratR.add (ratR.mul (b8 β) (ratR.add ratR.one (ratR.neg ((HaarGenE.haarGen G h hh n).ev (wL G.N l) c))))
          ((HaarGenE.haarGen G h hh n).ev (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) ls) c) := fun l ls => by
      show (HaarGenE.haarGen G h hh n).ev ((HaarGenE.haarGen G h hh n).add ((HaarGenE.haarGen G h hh n).mul ((HaarGenE.haarGen G h hh n).const (b8 β))
        (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N l))) _) c = _
      have a1 := PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N l) c
      rw [(HaarGenE.haarGen G h hh n).ev_add, (HaarGenE.haarGen G h hh n).ev_mul, (HaarGenE.haarGen G h hh n).ev_const, a1]
    have s2 : (HaarGenE.haarGen G h hh n).ev (Sc β G.N (q :: r)) c = ratR.add (ratR.mul β (ratR.add ratR.one (ratR.neg
        ((HaarGenE.haarGen G h hh n).ev (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2) c)))) ((HaarGenE.haarGen G h hh n).ev (Sc β G.N r) c) := by
      show evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpAdd (mpMul (mpC β) (mpSub (mpC ratR.one) (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2))) (Sc β G.N r)) = _
      rw [eA, eM, eB, evP_C, evP_C]
      rfl
    have s3 : (HaarGenE.haarGen G h hh n).ev (tri8 G.N q.1 q.2.1 q.2.2.1 q.2.2.2) c =
        ratR.add (four (four (ratR.add ratR.one ratR.one))) (ratR.add (ratR.neg (ratR.mul (four (ratR.add ratR.one ratR.one))
          (ratR.add (ratR.add ((HaarGenE.haarGen G h hh n).ev (wL G.N q.1) c) ((HaarGenE.haarGen G h hh n).ev (wL G.N q.2.1) c))
            (ratR.add ((HaarGenE.haarGen G h hh n).ev (wL G.N q.2.2.1) c) ((HaarGenE.haarGen G h hh n).ev (wL G.N q.2.2.2) c)))))
          (ratR.add ((HaarGenE.haarGen G h hh n).ev (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2) c) (ratR.neg ratR.one))) := by
      show evP (HaarGenI.valOf (2 * G.N * G.N) c) (tri8 G.N q.1 q.2.1 q.2.2.1 q.2.2.2) = _
      unfold tri8
      rw [eA, evP_C, eA, eN, eM, evP_C, eA, eA, eA, eA, eN, evP_C]
      rfl
    have a1 := (HaarGenE.haarGen G h hh n).ev_add ((HaarGenE.haarGen G h hh n).mul ((HaarGenE.haarGen G h hh n).const β) (tri8 G.N q.1 q.2.1 q.2.2.1 q.2.2.2))
      ((HaarGenE.haarGen G h hh n).add (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (lks r)) ((HaarGenE.haarGen G h hh n).neg (Sc β G.N r))) c
    have a2 := (HaarGenE.haarGen G h hh n).ev_mul ((HaarGenE.haarGen G h hh n).const β) (tri8 G.N q.1 q.2.1 q.2.2.1 q.2.2.2) c
    have a3 := (HaarGenE.haarGen G h hh n).ev_const β c
    have a4 := (HaarGenE.haarGen G h hh n).ev_add (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (lks r)) ((HaarGenE.haarGen G h hh n).neg (Sc β G.N r)) c
    have a5 := (HaarGenE.haarGen G h hh n).ev_neg (Sc β G.N r) c
    have a6 := (HaarGenE.haarGen G h hh n).ev_add (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (lks (q :: r))) ((HaarGenE.haarGen G h hh n).neg (Sc β G.N (q :: r))) c
    have a7 := (HaarGenE.haarGen G h hh n).ev_neg (Sc β G.N (q :: r)) c
    rw [a1, a2, a3, a4, a5, a6, a7, s2, s3,
      show lks (q :: r) = q.1 :: q.2.1 :: q.2.2.1 :: q.2.2.2 :: lks r from rfl, s1, s1, s1, s1]
    unfold b8 four
    generalize (HaarGenE.haarGen G h hh n).ev (wL G.N q.1) c = x1
    generalize (HaarGenE.haarGen G h hh n).ev (wL G.N q.2.1) c = x2
    generalize (HaarGenE.haarGen G h hh n).ev (wL G.N q.2.2.1) c = x3
    generalize (HaarGenE.haarGen G h hh n).ev (wL G.N q.2.2.2) c = x4
    generalize (HaarGenE.haarGen G h hh n).ev (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2) c = y
    generalize (HaarGenE.haarGen G h hh n).ev (Sc β G.N r) c = s
    generalize (HaarGenE.haarGen G h hh n).ev (PeakProd.sumW ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N) (b8 β) (lks r)) c = z
    lib_ring

include hh in
/-- **the truncated partition function from below, for every G** -/
theorem wil_low (hN : 0 < G.N) (hβ : ratO.le ratR.zero β) (k : Nat) (M c : Q) (hM : h (w0p G.N (2 * k)) = M)
    (hc : h (mpSub (w0p G.N (2 * k)) (w0p G.N (2 * k + 1))) = ratR.mul c M)
    (hb : ratO.le (ratR.mul (cN ratR (lks (plaqL H0)).length) (ratR.mul (b8 β) c)) (ratR.mul β (cN ratR (plaqL H0).length))) (m : Nat) :
    ratO.le (ratR.mul (PolyJensen.E ratR (ratR.add (ratR.mul β (cN ratR (plaqL H0).length))
        (ratR.neg (ratR.mul (cN ratR (lks (plaqL H0)).length) (ratR.mul (b8 β) c)))) (2 * m + 2)) (pwR ratR M (nLinks H0)))
      (ratR.mul (qN (factN (2 * m + 2))) (ZNG G h H0 β (mpC oneQ) (2 * m + 2))) := by
  have hq : ∀ q, q ∈ plaqL H0 → q.1 < nLinks H0 ∧ q.2.1 < nLinks H0 ∧ q.2.2.1 < nLinks H0 ∧ q.2.2.2 < nLinks H0 := fun q hq => GapWilson.quad_lt H0 q (memL_of q _ hq)
  rw [← z_eq G h hh H0 β]
  exact PeakZ.z_peak ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) one_nn (qL G h hh (nLinks H0) k) (wL G.N)
    (at_qL G h hh (nLinks H0) k) (at_wL G h hh (nLinks H0)) M c (b8 β)
    (fun i hi => (int_q G h hh (nLinks H0) k i hi).1.trans hM) (fun i hi => (int_q G h hh (nLinks H0) k i hi).2.trans hc)
    (fun i hi => cert_q2 G h hh (nLinks H0) hN k i hi) (lks (plaqL H0)) (lks_lt (nLinks H0) (plaqL H0) hq) (Sc β G.N (plaqL H0))
    (cert_all G h hh β (nLinks H0) hN hβ (plaqL H0) hq) (Yc G H0 β) (ratR.mul β (cN ratR (plaqL H0).length)) (fun c => by
      show evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul (mpC β) (wilsonSumG G H0)) = ratR.add _ (ratR.neg (evP (HaarGenI.valOf (2 * G.N * G.N) c) (Sc β G.N (plaqL H0))))
      have e : evP (HaarGenI.valOf (2 * G.N * G.N) c) (wilsonSumG G H0) = sw (HaarGenI.valOf (2 * G.N * G.N) c) G.N (plaqL H0) :=
        (wsum_ev G hN H0 _).symm.trans (sumR_nth (fun q => evP (HaarGenI.valOf (2 * G.N * G.N) c) (wM G.N q.1 q.2.1 q.2.2.1 q.2.2.2)) (plaqL H0))
      rw [eM, evP_C, e, ev_Sc]
      lib_ring) hb m

end

/-! ## SU(2) -/

/-- 96/(4k+6) at k = j + 23 -/
def loss (j : Nat) : Q := ratR.mul (four (four (ratR.add ratR.one ratR.one))) (LinkWSU2.cc (2 * (j + 23)))

theorem loss_mul (j : Nat) : ratR.mul (qN (4 * j + 98)) (loss j) = qN 96 := by
  have a := LinkWSU2.cc_mul (2 * (j + 23))
  rw [show 2 * (2 * (j + 23)) + 6 = 4 * j + 98 by lib_nat] at a
  unfold loss
  generalize LinkWSU2.cc (2 * (j + 23)) = c at a ⊢
  generalize qN (4 * j + 98) = z at a ⊢
  refine Eq.trans (b := ratR.mul (four (four (ratR.add ratR.one ratR.one))) (ratR.mul z c)) ?_ ?_
  · unfold four
    lib_ring
  · rw [a]
    have t : ∀ x : Nat, four (qN x) = qN (4 * x) := fun x => by
      rw [show 4 * x = (x + x) + (x + x) by lib_nat, qN_add, qN_add]
      rfl
    have o : ratR.add ratR.one ratR.one = qN 2 := by
      rw [show qN 2 = ratR.add (qN 1) ratR.one from qN_succ 1, show qN 1 = ratR.add (qN 0) ratR.one from qN_succ 0, qN_zero]
      lib_ring
    rw [o, t, t, ← qN_mul]

/-- **the loss is at most 1** -/
theorem loss_le (j : Nat) : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (loss j))) := by
  have a := loss_mul j
  apply B2Box.nn_cancel ratR ratO (qN (4 * j + 98)) _ (by
    rw [← HaarPos.cN_q]
    exact SU2CharExp.pos_of_ge_one ratR ratO one_nn HaarGenS.one_ne _ (Nat.succ_le_succ (Nat.zero_le _)))
  refine ratO.le_trans _ _ _ (B2Box.cN_nn ratR ratO one_nn (4 * j + 2)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [HaarPos.cN_q]
  refine Eq.trans (b := ratR.add (qN (4 * j + 98)) (ratR.neg (ratR.mul (qN (4 * j + 98)) (loss j)))) ?_ ?_
  · rw [a, show 4 * j + 98 = (4 * j + 2) + 96 from rfl, qN_add (4 * j + 2) 96]
    generalize qN 96 = z
    generalize qN (4 * j + 2) = y
    lib_ring
  · generalize qN (4 * j + 98) = z
    generalize loss j = l
    lib_ring

/-- **the SU(2) Wilson partition function from below, at every β ≥ 0, box and truncation order** -/
theorem wil_su2 (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le (ratR.mul (PolyJensen.E ratR (ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (ratR.add ratR.one (ratR.neg (loss j)))) (2 * m + 2))
        (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nLinks H0)))
      (ratR.mul (qN (factN (2 * m + 2))) (ZNG SU2 haarSU2 H0 β (mpC oneQ) (2 * m + 2))) := by
  have e : ratR.mul (cN ratR (lks (plaqL H0)).length) (ratR.mul (b8 β) (LinkWSU2.cc (2 * (j + 23)))) =
      ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (loss j) := by
    rw [lks_len, SU2CharExp.cN_mul]
    unfold b8 loss four
    show ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _) _ = _
    generalize cN ratR (plaqL H0).length = p
    generalize LinkWSU2.cc (2 * (j + 23)) = c
    lib_ring
  have nn : ratO.le ratR.zero (ratR.mul β (cN ratR (plaqL H0).length)) := ratO.mul_nonneg _ _ hβ (B2Box.cN_nn ratR ratO one_nn _)
  have w := wil_low SU2 haarSU2 HaarOKSU2.haar_ok H0 β (Nat.succ_pos 1) hβ (j + 23) _ (LinkWSU2.cc (2 * (j + 23))) rfl (LinkWSU2.w_gap (2 * (j + 23))) (by
    rw [e]
    apply VThetaLo.le_of_sub_nn ratR ratO
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ nn (loss_le j)) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize ratR.mul β (cN ratR (plaqL H0).length) = x
    generalize loss j = l
    lib_ring) m
  rw [e] at w
  rw [show ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (ratR.add ratR.one (ratR.neg (loss j))) =
      ratR.add (ratR.mul β (cN ratR (plaqL H0).length)) (ratR.neg (ratR.mul (ratR.mul β (cN ratR (plaqL H0).length)) (loss j))) by
    generalize ratR.mul β (cN ratR (plaqL H0).length) = x
    generalize loss j = l
    lib_ring]
  exact w

/-- **1 ≤ (2k+1)² ∫ w^(2k)** -/
theorem m_low (k : Nat) : ratO.le ratR.one (ratR.mul (qN ((2 * k + 1) * (2 * k + 1))) (haarSU2 (w0p 2 (2 * k)))) := LinkWSU2.w_low (2 * k)

end WilPart

#print axioms WilPart.zt_eq
#print axioms WilPart.z_eq
#print axioms WilPart.cert_all
#print axioms WilPart.wil_low
#print axioms WilPart.loss_mul
#print axioms WilPart.loss_le
#print axioms WilPart.wil_su2
#print axioms WilPart.m_low

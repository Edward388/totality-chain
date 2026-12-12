/-
  ym/PlaqW — T45C-g1 step 30 (plaquette weights, part 5): the normalised plaquette variable w_p = Re tr(P)/N as a code of
  the polynomial model haarGen, with certified bounds 1 − w_p ≥ 0 and 1 + w_p ≥ 0 (for N ≥ 1 and links in the box).
  With PowCertE this certifies every power and every nonnegative polynomial combination of w_p.
    nQ_nn, two_nQ_ne     N ≥ 0 and 2N ≠ 0 (N ≥ 1) in Q
    wM                   w_p = (2N)⁻¹ (Re tr P + Re tr P)
    cert_w               Cert(1 − w_p) and Cert(1 + w_p) in haarGen G h hh L
  Lean 4 core only, no axioms.
-/
import ym.PlaqCert

namespace PlaqW

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqCert Open.YangMillsC.RatORing

theorem nQ_succ (N : Nat) : nQ (N + 1) = ratR.add (nQ N) ratR.one := sQ_succ N _

theorem add_nn {a b : Q} (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := by
  have h := ratO.add_le_add _ _ _ _ ha hb
  rw [show ratR.add ratR.zero ratR.zero = ratR.zero from by lib_ring] at h
  exact h

theorem nQ_nn : ∀ N : Nat, ratO.le ratR.zero (nQ N)
  | 0 => ratO.le_refl _
  | N + 1 => by rw [nQ_succ]; exact add_nn (nQ_nn N) RatORing.one_nn

/-- s ≥ 0 ⇒ s + 1 ≠ 0 -/
theorem succ_ne (s : Q) (hs : ratO.le ratR.zero s) : ratR.add s ratR.one ≠ ratR.zero := fun e => by
  have a := ratO.add_le_add _ _ _ _ hs (ratO.le_refl ratR.one)
  rw [e, show ratR.add ratR.zero ratR.one = ratR.one from by lib_ring] at a
  exact HaarGenS.one_ne (ratO.le_antisymm _ _ a RatORing.one_nn)

theorem two_nQ_ne (N : Nat) (hN : 0 < N) : ratR.add (nQ N) (nQ N) ≠ ratR.zero := by
  cases N with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ M =>
    rw [nQ_succ, show ratR.add (ratR.add (nQ M) ratR.one) (ratR.add (nQ M) ratR.one) =
      ratR.add (ratR.add (ratR.add (nQ M) (nQ M)) ratR.one) ratR.one from by
        generalize nQ M = x; lib_ring]
    exact succ_ne _ (add_nn (add_nn (nQ_nn M) (nQ_nn M)) RatORing.one_nn)

theorem inv_nn (x : Q) (hx : ratO.le ratR.zero x) (h0 : x ≠ ratR.zero) : ratO.le ratR.zero (invQ x) := by
  have hx' : ratPos.nn x := RatORing.nn_of_eq (by unfold sub; lib_ring) hx
  have t : ratPos.nn (invQ x) := LibOF.nn_inv ratR ratPos ratOF x hx' h0
  rw [RatORing.le_iff]
  have e : sub ratR (invQ x) ratR.zero = invQ x := by
    unfold sub
    generalize invQ x = u
    lib_ring
  rw [e]
  exact t

/-- w_p = (2N)⁻¹ (Re tr P + Re tr P) -/
def wM (N a b c d : Nat) : MP :=
  mpMul (mpC (invQ (ratR.add (nQ N) (nQ N)))) (mpAdd (rtrM N (plaqM N a b c d)) (rtrM N (plaqM N a b c d)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **1 − w_p and 1 + w_p are certified** -/
theorem cert_w (L a b c d : Nat) (hN : 0 < G.N) (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L) :
    (HaarGenE.haarGen G h hh L).Cert ((HaarGenE.haarGen G h hh L).add ((HaarGenE.haarGen G h hh L).const ratR.one)
        ((HaarGenE.haarGen G h hh L).neg (wM G.N a b c d))) ∧
      (HaarGenE.haarGen G h hh L).Cert ((HaarGenE.haarGen G h hh L).add ((HaarGenE.haarGen G h hh L).const ratR.one)
        (wM G.N a b c d)) := by
  have hne := two_nQ_ne G.N hN
  have hk : ratO.le ratR.zero (invQ (ratR.add (nQ G.N) (nQ G.N))) :=
    inv_nn _ (add_nn (nQ_nn G.N) (nQ_nn G.N)) hne
  have hkk : ratR.mul (invQ (ratR.add (nQ G.N) (nQ G.N))) (ratR.add (nQ G.N) (nQ G.N)) = ratR.one :=
    (ratR.mul_comm _ _).trans (mul_invQ _ hne)
  constructor
  · refine (HaarGenE.haarGen G h hh L).cert_ext (mpMul (mpC (invQ (ratR.add (nQ G.N) (nQ G.N)))) (gapM G.N a b c d)) _
      (fun y => ?_) ((HaarGenE.haarGen G h hh L).cert_mul _ _ ((HaarGenE.haarGen G h hh L).cert_const _ hk)
        (cert_gap G (fun c => c) L a b c d ha hb hc hd))
    show evP (HaarGenI.valOf (2 * G.N * G.N) y) (mpMul (mpC (invQ (ratR.add (nQ G.N) (nQ G.N)))) (gapM G.N a b c d)) =
      evP (HaarGenI.valOf (2 * G.N * G.N) y) (mpAdd (mpC ratR.one) (mpNeg (wM G.N a b c d)))
    rw [evP_mul, evP_C, evP_add, evP_C, evP_neg]
    show _ = ratR.add ratR.one (ratR.neg (evP _ (mpMul _ _)))
    rw [evP_mul, evP_C, evP_add]
    unfold gapM
    rw [evP_sub, evP_C, evP_add]
    generalize evP (HaarGenI.valOf (2 * G.N * G.N) y) (rtrM G.N (plaqM G.N a b c d)) = t
    generalize invQ (ratR.add (nQ G.N) (nQ G.N)) = k at hkk ⊢
    generalize nQ G.N = n at hkk ⊢
    show ratR.mul k (ratR.add (ratR.add n n) (ratR.neg (ratR.add t t))) =
      ratR.add ratR.one (ratR.neg (ratR.mul k (ratR.add t t)))
    rw [← hkk]
    lib_ring
  · refine (HaarGenE.haarGen G h hh L).cert_ext (mpMul (mpC (invQ (ratR.add (nQ G.N) (nQ G.N)))) (gapPM G.N a b c d)) _
      (fun y => ?_) ((HaarGenE.haarGen G h hh L).cert_mul _ _ ((HaarGenE.haarGen G h hh L).cert_const _ hk)
        (cert_gapP G (fun c => c) L a b c d ha hb hc hd))
    show evP (HaarGenI.valOf (2 * G.N * G.N) y) (mpMul (mpC (invQ (ratR.add (nQ G.N) (nQ G.N)))) (gapPM G.N a b c d)) =
      evP (HaarGenI.valOf (2 * G.N * G.N) y) (mpAdd (mpC ratR.one) (wM G.N a b c d))
    rw [evP_mul, evP_C, evP_add, evP_C]
    unfold wM gapPM
    rw [evP_mul, evP_C, evP_add, evP_C, evP_add]
    generalize evP (HaarGenI.valOf (2 * G.N * G.N) y) (rtrM G.N (plaqM G.N a b c d)) = t
    generalize invQ (ratR.add (nQ G.N) (nQ G.N)) = k at hkk ⊢
    generalize nQ G.N = n at hkk ⊢
    show ratR.mul k (ratR.add (ratR.add n n) (ratR.add t t)) = ratR.add ratR.one (ratR.mul k (ratR.add t t))
    rw [← hkk]
    lib_ring

end

end PlaqW

#print axioms PlaqW.nQ_nn
#print axioms PlaqW.two_nQ_ne
#print axioms PlaqW.inv_nn
#print axioms PlaqW.cert_w

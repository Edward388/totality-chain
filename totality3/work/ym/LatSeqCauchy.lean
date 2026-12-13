/-
  ym/LatSeqCauchy — T45C-g5 step 7: the normalised lattice expectations of stmt/clay/WilsonG converge in the
  truncation order.  For every gauge group G with a Haar integral, the periodic box H and an observable F certified
  in [−1, 1]:
    zng_rcauchy   N ↦ Z_N(F) is a rational Cauchy sequence (ym/ZNGCauchy with δ = e/4)
    rcauchy_tail  a sequence whose tail n ↦ s(n + N0) is Cauchy is Cauchy
    lat_cauchy    if Z_N(1) ≥ c > 0 for N ≥ N0, then latSeqG = Z_N(F)/Z_N(1) is Cauchy (lib CRealInv.cauchy_inv
                  for 1/Z_N(1) and CauchyMul.cauchy_mul for the product)
  With ym/ZLowN.z_eventually (Z_N(1) ≥ c from some order on, at strong coupling) this gives the infinite-order limit
  ⟨F⟩ = lim_N Z_N(F)/Z_N(1) on every fixed box.
  Lean 4 core only, no axioms.
-/
import ym.ZNGCauchy
import ym.GapWilsonZ
import ym.RNonnegOf
import lib.CRealInv
import lib.CauchyMul

namespace LatSeqCauchy

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP ApproxCS

/-- a sequence with a Cauchy tail is Cauchy -/
theorem rcauchy_tail (s : Nat → Q) (N0 : Nat) (h : RCauchy (fun n => s (n + N0))) : RCauchy s := by
  intro e he
  obtain ⟨M, hM⟩ := h e he
  refine ⟨M + N0, fun m n hm hn => ?_⟩
  obtain ⟨a, ha⟩ := ZNGCauchy.le_dest hm
  obtain ⟨b, hb⟩ := ZNGCauchy.le_dest hn
  have t : LibCauchy.Close ratR ratPos e (s (M + a + N0)) (s (M + b + N0)) :=
    hM (M + a) (M + b) (Nat.le_add_right M a) (Nat.le_add_right M b)
  have e1 : M + a + N0 = m := by rw [← ha]; lib_nat
  have e2 : M + b + N0 = n := by rw [← hb]; lib_nat
  rw [e1, e2] at t
  exact t

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the truncated Wilson integrals of a bounded observable are Cauchy** -/
theorem zng_rcauchy (hN : 0 < G.N) (H : Nat) (β : Q) (hβ : ratPos.nn β) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one F) :
    RCauchy (fun N => ZNG G h H β F N) := by
  intro e he
  have h3 : ratPos.nn (ratR.add (ratR.add ratR.one ratR.one) ratR.one) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) (LibOF.nn_one ratR ratPos)) (LibOF.nn_one ratR ratPos)
  obtain ⟨δ, hδ, hδ0, _, eδ⟩ := RNonnegOf.pick_delta _ e h3 he.1 he.2
  obtain ⟨N1, hN1⟩ := ZNGCauchy.zng_cauchy G h hh hN H β hβ δ hδ hδ0
  refine ⟨N1, fun m n hm hn => ?_⟩
  have t := hN1 F ratR.one one_nn hF m n hm hn
  have e4 : ratR.mul ratR.one (ratR.add (ratR.add δ δ) (ratR.add δ δ)) = e := by
    rw [eδ]; lib_ring
  rw [e4] at t
  exact t

include hh in
/-- **the normalised expectations Z_N(F)/Z_N(1) are Cauchy in N** -/
theorem lat_cauchy (hN : 0 < G.N) (H : Nat) (β : Q) (hβ : ratPos.nn β) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one F)
    (c : Q) (hc : ratPos.nn c) (hc0 : c ≠ ratR.zero) (N0 : Nat)
    (hlow : ∀ n, N0 ≤ n → ratO.le c (ZNG G h H β (mpC ratR.one) n)) :
    RCauchy (latSeqG G h H β F) := by
  have b1 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one (mpC ratR.one) :=
    GapWilsonZ.bd_one G h hh (nLinks H)
  have c1 := zng_rcauchy G h hh hN H β hβ (mpC ratR.one) b1
  have cF := zng_rcauchy G h hh hN H β hβ F hF
  let x : LibCReal.CR ratR ratPos := ⟨fun N => ZNG G h H β (mpC ratR.one) N, c1⟩
  have ci := LibCRealInv.cauchy_inv ratR ratPos ratOF x N0 ⟨hc, hc0⟩ hlow
  have cFt : RCauchy (fun n => ZNG G h H β F (n + N0)) := fun e he => by
    obtain ⟨M, hM⟩ := cF e he
    exact ⟨M, fun m n hm hn => hM (m + N0) (n + N0) (Nat.le_trans hm (Nat.le_add_right m N0))
      (Nat.le_trans hn (Nat.le_add_right n N0))⟩
  have cm := LibCauchy.cauchy_mul ratR ratPos ratOF ExpRat.one_ne cFt ci
  exact rcauchy_tail _ N0 cm

end

end LatSeqCauchy

#print axioms LatSeqCauchy.rcauchy_tail
#print axioms LatSeqCauchy.zng_rcauchy
#print axioms LatSeqCauchy.lat_cauchy

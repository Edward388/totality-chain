/-
  lib/CsPartialTwo.lean — T46 shared library: the cosine partial sums at 2 are at most −1/4
  (ordered field, 1 ≠ 0; h = 1/2). With a'_k = 2^{2k+2}/(2k+2)! (decreasing):
    dec_two                 a'_{k+1} ≤ a'_k
    inv3_le                 1/3 ≤ 3/8
    et24_le                 2⁴/4! ≤ 16 h (3/8) h²  (= 3/4)
    cs_partial_two          cs 2 (j+2) ≤ −h²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtBound2
import lib.CsMono
import lib.CsSnCauchy2

namespace LibCsPartialTwo
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest
  LibSinCosSeries LibExpNearOne2 LibCsNearFourth LibCsSnNearZero LibSnMono LibCsMono LibEtBound2 LibSnCsAlt

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem dec_two (k : Nat) : le K P (et K P F (two K) (2 * k + 4)) (et K P F (two K) (2 * k + 2)) := by
  have n2 := LibGeomCauchy.nn_two K P
  have hv0 := hv_nn K P F h10
  have l3 : le K P (F.inv (castN K (2 * k + 3))) (hv K P F) := inv_le_hv K P F h10 (2 * k + 1)
  have l4 : le K P (F.inv (castN K (2 * k + 4))) (K.mul (hv K P F) (hv K P F)) := inv4_le K P F h10 (2 * k)
  have t := le_mul2 K P (P.nn_mul _ _ n2 (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (2 * k + 3)) (castN_ne K P F h10 (2 * k + 2))))
    (P.nn_mul _ _ n2 (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (2 * k + 4)) (castN_ne K P F h10 (2 * k + 3))))
    (le_mul_left K P n2 l3) (le_mul_left K P n2 l4)
  have E := hv_two K P F h10
  have q := P.nn_mul _ _ (LibExpMono.et_nn K P F h10 n2 (2 * k + 2)) (P.nn_add _ _ hv0 t)
  show P.nn (sub K (et K P F (two K) (2 * k + 2))
    (K.mul (K.mul (K.mul (K.mul (et K P F (two K) (2 * k + 2)) (two K)) (F.inv (castN K (2 * k + 3)))) (two K))
      (F.inv (castN K (2 * k + 4)))))
  rw [show K.mul (et K P F (two K) (2 * k + 2)) (K.add (hv K P F)
      (sub K (K.mul (K.mul (two K) (hv K P F)) (K.mul (two K) (K.mul (hv K P F) (hv K P F))))
        (K.mul (K.mul (two K) (F.inv (castN K (2 * k + 3)))) (K.mul (two K) (F.inv (castN K (2 * k + 4)))))))
    = sub K (et K P F (two K) (2 * k + 2))
      (K.mul (K.mul (K.mul (K.mul (et K P F (two K) (2 * k + 2)) (two K)) (F.inv (castN K (2 * k + 3)))) (two K))
        (F.inv (castN K (2 * k + 4)))) by
    have E' := E
    unfold two at E' ⊢; unfold sub
    lib_lc K [E'] [K.mul (et K P F (K.add K.one K.one) (2 * k + 2)) (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (hv K P F)) (hv K P F)) (hv K P F)) K.one)]] at q
  exact q

include h10 in
theorem inv3_le : le K P (F.inv (castN K 3)) (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) := by
  have E := hv_two K P F h10
  have hv0 := hv_nn K P F h10
  exact inv_le K P F (LibOF.nn_castN K P 3) (castN_ne K P F h10 2) (by
    rw [show sub K (K.mul (castN K 3) (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F)))) K.one
        = K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F) by
      show sub K (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero)))
        (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F)))) K.one = _
      unfold two at E; unfold sub
      lib_lc K [E] [K.add (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.add K.one K.one) (hv K P F))) K.one]]
    exact P.nn_mul _ _ (P.nn_mul _ _ hv0 hv0) hv0)

include h10 in
theorem et24_le : le K P (et K P F (two K) 4) (K.mul (K.mul (S16 K) (hv K P F)) (K.mul (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) (K.mul (hv K P F) (hv K P F)))) := by
  have n3 := LibOF.nn_inv K P F _ (LibOF.nn_castN K P 3) (castN_ne K P F h10 2)
  have n4 := LibOF.nn_inv K P F _ (LibOF.nn_castN K P 4) (castN_ne K P F h10 3)
  have l4 : le K P (F.inv (castN K 4)) (K.mul (hv K P F) (hv K P F)) := inv4_le K P F h10 0
  have t := le_mul_left K P (P.nn_mul _ _ (LibCsSnCauchy2.s16_nn K P) (hv_nn K P F h10)) (le_mul2 K P n3 n4 (inv3_le K P F h10) l4)
  show le K P (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (two K)) (F.inv (castN K 1))) (two K))
    (F.inv (castN K 2))) (two K)) (F.inv (castN K 3))) (two K)) (F.inv (castN K 4))) _
  rw [inv_one K P F h10, inv_castN_two K P F, show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (two K)) K.one) (two K))
    (hv K P F)) (two K)) (F.inv (castN K 3))) (two K)) (F.inv (castN K 4))
    = K.mul (K.mul (S16 K) (hv K P F)) (K.mul (F.inv (castN K 3)) (F.inv (castN K 4))) by unfold S16; lib_ring]
  exact t

include h10 in
/-- **cs 2 (j+2) ≤ −1/4.** -/
theorem cs_partial_two (j : Nat) : le K P (cs K P F (two K) (j + 2)) (K.neg (K.mul (hv K P F) (hv K P F))) := by
  have n2 := LibGeomCauchy.nn_two K P
  have tb := tail_bound K P (fun k => et K P F (two K) (2 * k + 2)) (fun k => LibExpMono.et_nn K P F h10 n2 (2 * k + 2))
    (fun k => dec_two K P F h10 k) j 1
  have hs := alt_shift K (fun k => et K P F (two K) (2 * k + 2)) j 1
  have t4 : le K P (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j) (et K P F (two K) 4) := tb.2
  have u := le_trans K P t4 (et24_le K P F h10)
  have e1 : cs K P F (two K) (j + 2) = K.add K.one (K.neg (sub K (K.mul (K.mul (two K) (two K)) (hv K P F))
      (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j))) := by
    show cs K P F (two K) ((j + 1) + 1) = _
    rw [cs_split K P F (two K) (j + 1), fsum_neg_sgn K (fun k => et K P F (two K) (2 * k + 2)) (j + 1)]
    show K.add K.one (K.neg (alt K (fun k => et K P F (two K) (2 * k + 2)) (j + 1))) = _
    rw [show j + 1 = 1 + j from Nat.add_comm j 1, hs]
    show K.add K.one (K.neg (K.add (K.add K.zero (K.mul K.one (et K P F (two K) 2)))
      (K.mul (K.neg K.one) (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j)))) = _
    rw [et_two K P F h10 (two K)]; unfold sub; lib_ring
  rw [e1]
  have E := hv_two K P F h10
  have q : P.nn (sub K (K.mul (K.mul (S16 K) (hv K P F)) (K.mul (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) (K.mul (hv K P F) (hv K P F)))) (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j)) := u
  show P.nn (sub K (K.neg (K.mul (hv K P F) (hv K P F))) (K.add K.one (K.neg (sub K (K.mul (K.mul (two K) (two K)) (hv K P F))
      (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j)))))
  rw [show sub K (K.mul (K.mul (S16 K) (hv K P F)) (K.mul (K.add (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) (K.mul (hv K P F) (hv K P F)))) (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j)
    = sub K (K.neg (K.mul (hv K P F) (hv K P F))) (K.add K.one (K.neg (sub K (K.mul (K.mul (two K) (two K)) (hv K P F))
      (tail K (fun k => et K P F (two K) (2 * k + 2)) 1 j)))) by
    unfold S16 two at *; unfold sub
    lib_lc K [E] [(K.add (K.add (K.add (K.add (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.one))))))) (K.mul (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.one))))))))))) (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.one))))) (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F)))) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (hv K P F) (hv K P F)))) (K.mul (K.add K.one K.one) (hv K P F))) (K.neg K.one))]] at q
  exact q

end LibCsPartialTwo

#print axioms LibCsPartialTwo.dec_two
#print axioms LibCsPartialTwo.inv3_le
#print axioms LibCsPartialTwo.et24_le
#print axioms LibCsPartialTwo.cs_partial_two

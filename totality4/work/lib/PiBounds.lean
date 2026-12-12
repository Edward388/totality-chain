/-
  lib/PiBounds.lean — T46 shared library: exact rational values of short cosine partial sums at 3/2 and 13/8,
  and the resulting signs of the cosine limit (ordered field, 1 ≠ 0; h = 1/2).
    fct, pwr, et_fact        k! · x^k/k! = x^k
    nn_of_mul                c > 0, c·d = k ≥ 0 ⇒ d ≥ 0
    cs4_val                  46080 (cs (3h) 4 − h⁴) = 351           (so cs(3/2) 4 ≥ 1/16)
    cs3_val                  98304 (−(cs (13h³) 3 + h⁶)) = 1391      (so cs(13/8) 3 ≤ −1/64)
    cos_three_halves         C = lim cs (3/2) ⇒ 1/16 − e ≤ C
    cos_thirteen_eighths     C = lim cs (13/8) ⇒ C ≤ e − 1/64
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAltTwo
import lib.RingZ
import lib.LinComb

namespace LibPiBounds
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibCsAltTwo

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def fct : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fct k

def pwr (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pwr x k) x

include h10 in
/-- k! · (x^k / k!) = x^k. -/
theorem et_fact (x : R) : ∀ k, K.mul (castN K (fct k)) (et K P F x k) = pwr K x k
  | 0 => show K.mul (K.add K.one K.zero) K.one = K.one by lib_ring
  | k + 1 => by
    have ih := et_fact x k
    have mi := F.mul_inv (castN K (k + 1)) (castN_ne K P F h10 k)
    show K.mul (castN K ((k + 1) * fct k)) (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) = K.mul (pwr K x k) x
    rw [LibRingZ.castN_mul' K (k + 1) (fct k)]
    lib_lc K [mi, ih] [K.mul (K.mul (castN K (fct k)) (et K P F x k)) x, x]

include F in
/-- c ≥ 0, c ≠ 0, c·d = k ≥ 0 ⇒ d ≥ 0. -/
theorem nn_of_mul {c d k : R} (hc : P.nn c) (h0 : c ≠ K.zero) (e : K.mul c d = k) (hk : P.nn k) : P.nn d := by
  have t : d = K.mul (F.inv c) k := by
    rw [← e]; lib_lc K [F.mul_inv c h0] [K.neg d]
  rw [t]; exact P.nn_mul _ _ (LibOF.nn_inv K P F c hc h0) hk

theorem close_z {x y s : R} (key : sub K x y = s) (hs : s = K.zero) : x = y := LibLC.close K x y s key hs

include h10 in
/-- 46080 (cs (3/2) 4 − 1/16) = 351. -/
theorem cs4_val : K.mul (castN K 46080) (sub K (cs K P F (K.mul (castN K 3) (hv K P F)) 4) (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) = castN K 351 := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hh : K.mul (castN K 2) (hv K P F) = K.one := by
    show K.mul (K.add K.one (K.add K.one K.zero)) (hv K P F) = K.one; lib_lc K [hh2] [K.one]
  have e1 : K.mul (castN K 2) (et K P F (K.mul (castN K 3) (hv K P F)) 2) = (K.mul (K.mul K.one (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) := et_fact K P F h10 _ 2
  have e2 : K.mul (castN K 24) (et K P F (K.mul (castN K 3) (hv K P F)) 4) = (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) := et_fact K P F h10 _ 4
  have e3 : K.mul (castN K 720) (et K P F (K.mul (castN K 3) (hv K P F)) 6) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) := et_fact K P F h10 _ 6
  have ex : cs K P F (K.mul (castN K 3) (hv K P F)) 4 = (sub K (K.add (sub K K.one (et K P F (K.mul (castN K 3) (hv K P F)) 2)) (et K P F (K.mul (castN K 3) (hv K P F)) 4)) (et K P F (K.mul (castN K 3) (hv K P F)) 6)) := by
    show K.add (K.add (K.add (K.add K.zero (K.mul K.one K.one)) (K.mul (K.neg K.one) (et K P F (K.mul (castN K 3) (hv K P F)) 2)))
      (K.mul (K.neg (K.neg K.one)) (et K P F (K.mul (castN K 3) (hv K P F)) 4))) (K.mul (K.neg (K.neg (K.neg K.one))) (et K P F (K.mul (castN K 3) (hv K P F)) 6)) = _
    unfold sub; lib_ring
  rw [ex]
  refine close_z K (s := (K.add (K.mul (K.neg (castN K 23040)) (sub K (K.mul (castN K 2) (et K P F (K.mul (castN K 3) (hv K P F)) 2)) (K.mul (K.mul K.one (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))))) (K.add (K.mul (castN K 1920) (sub K (K.mul (castN K 24) (et K P F (K.mul (castN K 3) (hv K P F)) 4)) (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))))) (K.add (K.mul (K.neg (castN K 64)) (sub K (K.mul (castN K 720) (et K P F (K.mul (castN K 3) (hv K P F)) 6)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))) (K.mul (castN K 3) (hv K P F))))) (K.mul (K.add (K.mul (K.neg (castN K 45729)) K.one) (K.add (K.mul (K.neg (castN K 45729)) (K.mul K.one (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 6111) (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 6111) (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 729)) (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.mul (K.neg (castN K 729)) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))))))))) (sub K (K.mul (castN K 2) (hv K P F)) K.one)))))) (by unfold sub; lib_ringz) ?_
  rw [LibLC.sub_zero_of K e1, LibLC.sub_zero_of K e2, LibLC.sub_zero_of K e3, LibLC.sub_zero_of K hh]
  lib_ringz

include h10 in
/-- 98304 (−(cs (13/8) 3 + 1/64)) = 1391. -/
theorem cs3_val : K.mul (castN K 98304) (K.neg (K.add (cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 3) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) = castN K 1391 := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hh : K.mul (castN K 2) (hv K P F) = K.one := by
    show K.mul (K.add K.one (K.add K.one K.zero)) (hv K P F) = K.one; lib_lc K [hh2] [K.one]
  have e1 : K.mul (castN K 2) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 2) = (K.mul (K.mul K.one (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) := et_fact K P F h10 _ 2
  have e2 : K.mul (castN K 24) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 4) = (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) := et_fact K P F h10 _ 4
  have ex : cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 3 = (K.add (sub K K.one (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 2)) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 4)) := by
    show K.add (K.add (K.add K.zero (K.mul K.one K.one)) (K.mul (K.neg K.one) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 2)))
      (K.mul (K.neg (K.neg K.one)) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 4)) = _
    unfold sub; lib_ring
  rw [ex]
  refine close_z K (s := (K.add (K.mul (castN K 49152) (sub K (K.mul (castN K 2) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 2)) (K.mul (K.mul K.one (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))))) (K.add (K.mul (K.neg (castN K 4096)) (sub K (K.mul (castN K 24) (et K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 4)) (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))))) (K.mul (K.add (K.mul (castN K 99695) K.one) (K.add (K.mul (castN K 99695) (K.mul K.one (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 99695) (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 99695) (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 99695) (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 99695) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 28561)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 28561)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 28561)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 28561)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 28561)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.mul (K.neg (castN K 28561)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))))))))))))))) (sub K (K.mul (castN K 2) (hv K P F)) K.one))))) (by unfold sub; lib_ringz) ?_
  rw [LibLC.sub_zero_of K e1, LibLC.sub_zero_of K e2, LibLC.sub_zero_of K hh]
  lib_ringz

include h10 in
/-- **cos(3/2) ≥ 1/16** for the limit of the partial sums. -/
theorem cos_three_halves {C : R} (hC : SConv K P (kSp K P) (cs K P F (K.mul (castN K 3) (hv K P F))) C) :
    ∀ e, PosE K P e → le K P (sub K (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) e) C := by
  intro e he
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hh : K.mul (castN K 2) (hv K P F) = K.one := by
    show K.mul (K.add K.one (K.add K.one K.zero)) (hv K P F) = K.one; lib_lc K [hh2] [K.one]
  have hx0 : P.nn (K.mul (castN K 3) (hv K P F)) := P.nn_mul _ _ (LibOF.nn_castN K P 3) (hv_nn K P F h10)
  have hx2 : le K P (K.mul (castN K 3) (hv K P F)) (two K) := by
    unfold le; rw [show sub K (two K) (K.mul (castN K 3) (hv K P F)) = hv K P F by unfold two sub; lib_lc K [hh2] [K.neg (K.add K.one K.one)]]
    exact hv_nn K P F h10
  have d : P.nn (sub K (cs K P F (K.mul (castN K 3) (hv K P F)) 4) (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) :=
    nn_of_mul K P F (LibOF.nn_castN K P 46080) (castN_ne K P F h10 46079) (cs4_val K P F h10) (LibOF.nn_castN K P 351)
  have t : le K P (sub K (cs K P F (K.mul (castN K 3) (hv K P F)) 4) e) C := cs_lim_lower2 K P F h10 hx0 hx2 hC 1 e he
  refine le_trans K P ?_ t
  unfold le
  rw [show sub K (sub K (cs K P F (K.mul (castN K 3) (hv K P F)) 4) e) (sub K (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) e) = sub K (cs K P F (K.mul (castN K 3) (hv K P F)) 4) (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) by
    unfold sub; lib_ring]
  exact d

include h10 in
/-- **cos(13/8) ≤ −1/64** for the limit of the partial sums. -/
theorem cos_thirteen_eighths {C : R} (hC : SConv K P (kSp K P) (cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) C) :
    ∀ e, PosE K P e → le K P C (sub K e (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) := by
  intro e he
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hh : K.mul (castN K 2) (hv K P F) = K.one := by
    show K.mul (K.add K.one (K.add K.one K.zero)) (hv K P F) = K.one; lib_lc K [hh2] [K.one]
  have hn := hv_nn K P F h10
  have h3 : P.nn (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_one K P) hn) hn) hn
  have hx0 : P.nn (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) := P.nn_mul _ _ (LibOF.nn_castN K P 13) h3
  have hx2 : le K P (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) (two K) := by
    unfold le
    rw [show sub K (two K) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) = K.mul (castN K 3) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) by
      unfold two sub; lib_lc K [hh2] [K.neg (K.mul (K.add K.one K.one) (K.add (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (K.add (hv K P F) (hv K P F)) K.one)))]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P 3) h3
  have d : P.nn (K.neg (K.add (cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 3) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) :=
    nn_of_mul K P F (LibOF.nn_castN K P 98304) (castN_ne K P F h10 98303) (cs3_val K P F h10) (LibOF.nn_castN K P 1391)
  have t : le K P C (K.add (cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 3) e) := cs_lim_upper2' K P F h10 hx0 hx2 hC 1 e he
  refine le_trans K P t ?_
  unfold le
  rw [show sub K (sub K e (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.add (cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 3) e) = K.neg (K.add (cs K P F (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) 3) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) by
    unfold sub; lib_ring]
  exact d

end LibPiBounds

#print axioms LibPiBounds.et_fact
#print axioms LibPiBounds.nn_of_mul
#print axioms LibPiBounds.close_z
#print axioms LibPiBounds.cs4_val
#print axioms LibPiBounds.cs3_val
#print axioms LibPiBounds.cos_three_halves
#print axioms LibPiBounds.cos_thirteen_eighths

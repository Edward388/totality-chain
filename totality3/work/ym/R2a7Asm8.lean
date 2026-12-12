/-
  ym/R2a7Asm8 — T45, G56e-4b5 [T1] (R2a-7h): the assembled Boole-7 inequality for G = gq(Pc c) (c = 2S),
  w = 1 − u, q = 1 − x, with the head (R2a7Head), the end term (R2a7EndB.endlow, R2a7Qb.qsplit) and the remainder
  (R2a7Sum.bi_d, R2a7Poly.lk_d, R2a7Exch.exch):
      start_eq  1000·start(G) = 10c·HA + HB + 64000c·wq − 128·wq
      lk1s/lk2s Bd_d(I, u + 2I·x, x) = Σ_k I^k·C_dk(u, x)   (as sumN with the coefficient list C_d)
      bnd_b     |dltK G 8 i| ≤ b_i = c·wt_i·Bd1_i + wt_i·Bd2_i
      rem_b     Σ_{i<m} b_i ≤ c·Σ_k C1_k·M_k + Σ_k C2_k·M_k,   M_k = Σ_{i<m} i^k q^{i²}
      asm8      S·α + β ≤ 128000·Alt_m(ΔG) − 32000(2S + 1)·wq   with
                α = 64000·wq − 2000·Σ_k C1_k M_k − z·Qs,  β = −32128·wq − 1000·Σ_k C2_k M_k − z·Q0
  Lean 4 core only, no axioms.
-/
import ym.R2a7Asm7
import ym.R2a7Head
import ym.R2a7Exch
import ym.R2a7Qb
import ym.R2aLin
import ym.RingZ
import ym.R2a7Poly
import ym.R2aSum
import ym.HeatGoodL

namespace R2a7Asm8

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw1 (a : R) : pwR K a 1 = a := by
  show K.mul K.one a = a
  lib_ring

set_option maxHeartbeats 0 in
theorem start_eq (c w q : R) :
    K.mul (cN K 1000) (R2a7Asm7.start K (R2aDiff.gq K (R2a7EndB.Pc K c) w q))
      = K.add (K.add (K.mul (K.mul (cN K 10) c) (R2a7Head.HA K w q)) (R2a7Head.HB K w q))
          (K.add (K.mul (K.mul (cN K 64000) c) (K.mul w q)) (K.neg (K.mul (cN K 128) (K.mul w q)))) := by
  unfold R2a7Asm7.start R2aDiff.gq R2a7EndB.Pc R2a7Head.HA R2a7Head.HB
  have e1 : (0 + 1 : Nat) = 1 := rfl
  have e2 : (1 + 1 : Nat) = 2 := rfl
  have e3 : (2 + 1 : Nat) = 3 := rfl
  have e4 : (3 + 1 : Nat) = 4 := rfl
  have e5 : (4 + 1 : Nat) = 5 := rfl
  have e6 : (5 + 1 : Nat) = 6 := rfl
  have e7 : (6 + 1 : Nat) = 7 := rfl
  rw [e1, e2, e3, e4, e5, e6, e7, pw1 K w, show pwR K q (1 * 1) = q from pw1 K q]
  generalize pwR K w 0 = w0; generalize pwR K q (0 * 0) = q0
  generalize pwR K w 2 = w2; generalize pwR K w 3 = w3; generalize pwR K w 4 = w4
  generalize pwR K w 5 = w5; generalize pwR K w 6 = w6; generalize pwR K w 7 = w7
  generalize pwR K q (2 * 2) = q2; generalize pwR K q (3 * 3) = q3; generalize pwR K q (4 * 4) = q4
  generalize pwR K q (5 * 5) = q5; generalize pwR K q (6 * 6) = q6; generalize pwR K q (7 * 7) = q7
  unfold SU2Char.cN
  ring_z

theorem head8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c w q : R) (hc : O.le K.zero c)
    (a0 : O.le (K.mul (cN K 68) K.one) (K.mul (cN K 80) w)) (a1 : O.le (K.mul (cN K 80) w) (K.mul (cN K (68 + (11 + 1))) K.one))
    (b0 : O.le (K.mul (cN K 99) K.one) (K.mul (cN K 100) q)) (b1 : O.le (K.mul (cN K 100) q) (K.mul (cN K (99 + (0 + 1))) K.one)) :
    O.le (K.add (K.mul (K.mul (cN K 64000) c) (K.mul w q)) (K.neg (K.mul (cN K 128) (K.mul w q))))
      (K.mul (cN K 1000) (R2a7Asm7.start K (R2aDiff.gq K (R2a7EndB.Pc K c) w q))) := by
  rw [start_eq K c w q]
  have hA := R2a7Head.hA K O h1 h10 w q a0 a1 b0 b1
  have hB := R2a7Head.hB K O h1 h10 w q a0 a1 b0 b1
  have p := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 10) hc) hA) hB
  have s := O.add_le_add _ _ _ _ p (O.le_refl (K.add (K.mul (K.mul (cN K 64000) c) (K.mul w q)) (K.neg (K.mul (cN K 128) (K.mul w q)))))
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))

/-- the k-th entry of a list (0 past the end) -/
def nth : List R → Nat → R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: l, k + 1 => nth l k

/-- the coefficient lists C_1k, C_2k -/
def C1L (u x : R) : List R := [R2a7Poly.C1_0 K u x, R2a7Poly.C1_1 K u x, R2a7Poly.C1_2 K u x, R2a7Poly.C1_3 K u x, R2a7Poly.C1_4 K u x, R2a7Poly.C1_5 K u x, R2a7Poly.C1_6 K u x, R2a7Poly.C1_7 K u x, R2a7Poly.C1_8 K u x, R2a7Poly.C1_9 K u x]
def C2L (u x : R) : List R := [R2a7Poly.C2_0 K u x, R2a7Poly.C2_1 K u x, R2a7Poly.C2_2 K u x, R2a7Poly.C2_3 K u x, R2a7Poly.C2_4 K u x, R2a7Poly.C2_5 K u x, R2a7Poly.C2_6 K u x, R2a7Poly.C2_7 K u x, R2a7Poly.C2_8 K u x, R2a7Poly.C2_9 K u x, R2a7Poly.C2_10 K u x]

theorem getD_nn (h1 : O.le K.zero K.one) : ∀ (l : List R), R2aSum.allNN K O l → ∀ k, O.le K.zero (nth K l k)
  | [], _, _ => O.le_refl _
  | _ :: _, h, 0 => h.1
  | _ :: l, h, k + 1 => getD_nn h1 l h.2 k

theorem C1_nn (h1 : O.le K.zero K.one) (u x : R) (hu : O.le K.zero u) (hx : O.le K.zero x) :
    ∀ k, O.le K.zero (nth K (C1L K u x) k) :=
  getD_nn K O h1 _ ⟨R2a7Poly.nn1_0 K O h1 u x hu hx, ⟨R2a7Poly.nn1_1 K O h1 u x hu hx, ⟨R2a7Poly.nn1_2 K O h1 u x hu hx, ⟨R2a7Poly.nn1_3 K O h1 u x hu hx, ⟨R2a7Poly.nn1_4 K O h1 u x hu hx, ⟨R2a7Poly.nn1_5 K O h1 u x hu hx, ⟨R2a7Poly.nn1_6 K O h1 u x hu hx, ⟨R2a7Poly.nn1_7 K O h1 u x hu hx, ⟨R2a7Poly.nn1_8 K O h1 u x hu hx, ⟨R2a7Poly.nn1_9 K O h1 u x hu hx, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem C2_nn (h1 : O.le K.zero K.one) (u x : R) (hu : O.le K.zero u) (hx : O.le K.zero x) :
    ∀ k, O.le K.zero (nth K (C2L K u x) k) :=
  getD_nn K O h1 _ ⟨R2a7Poly.nn2_0 K O h1 u x hu hx, ⟨R2a7Poly.nn2_1 K O h1 u x hu hx, ⟨R2a7Poly.nn2_2 K O h1 u x hu hx, ⟨R2a7Poly.nn2_3 K O h1 u x hu hx, ⟨R2a7Poly.nn2_4 K O h1 u x hu hx, ⟨R2a7Poly.nn2_5 K O h1 u x hu hx, ⟨R2a7Poly.nn2_6 K O h1 u x hu hx, ⟨R2a7Poly.nn2_7 K O h1 u x hu hx, ⟨R2a7Poly.nn2_8 K O h1 u x hu hx, ⟨R2a7Poly.nn2_9 K O h1 u x hu hx, ⟨R2a7Poly.nn2_10 K O h1 u x hu hx, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem lk1s (I u x : R) :
    R2a7Coef.Bd1 K I (K.add u (K.mul (K.mul (cN K 2) I) x)) x
      = sumN K (fun k => K.mul (pwR K I k) (nth K (C1L K u x) k)) 10 := by
  have e : sumN K (fun k => K.mul (pwR K I k) (nth K (C1L K u x) k)) 10 =
      (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (pwR K I 0) (R2a7Poly.C1_0 K u x))) (K.mul (pwR K I 1) (R2a7Poly.C1_1 K u x))) (K.mul (pwR K I 2) (R2a7Poly.C1_2 K u x))) (K.mul (pwR K I 3) (R2a7Poly.C1_3 K u x))) (K.mul (pwR K I 4) (R2a7Poly.C1_4 K u x))) (K.mul (pwR K I 5) (R2a7Poly.C1_5 K u x))) (K.mul (pwR K I 6) (R2a7Poly.C1_6 K u x))) (K.mul (pwR K I 7) (R2a7Poly.C1_7 K u x))) (K.mul (pwR K I 8) (R2a7Poly.C1_8 K u x))) (K.mul (pwR K I 9) (R2a7Poly.C1_9 K u x))) := rfl
  rw [R2a7Poly.lk1, e]
  generalize pwR K I 0 = i0
  generalize pwR K I 1 = i1
  generalize pwR K I 2 = i2
  generalize pwR K I 3 = i3
  generalize pwR K I 4 = i4
  generalize pwR K I 5 = i5
  generalize pwR K I 6 = i6
  generalize pwR K I 7 = i7
  generalize pwR K I 8 = i8
  generalize pwR K I 9 = i9
  generalize R2a7Poly.C1_0 K u x = c0
  generalize R2a7Poly.C1_1 K u x = c1
  generalize R2a7Poly.C1_2 K u x = c2
  generalize R2a7Poly.C1_3 K u x = c3
  generalize R2a7Poly.C1_4 K u x = c4
  generalize R2a7Poly.C1_5 K u x = c5
  generalize R2a7Poly.C1_6 K u x = c6
  generalize R2a7Poly.C1_7 K u x = c7
  generalize R2a7Poly.C1_8 K u x = c8
  generalize R2a7Poly.C1_9 K u x = c9
  lib_ring

set_option maxHeartbeats 0 in
theorem lk2s (I u x : R) :
    R2a7Coef.Bd2 K I (K.add u (K.mul (K.mul (cN K 2) I) x)) x
      = sumN K (fun k => K.mul (pwR K I k) (nth K (C2L K u x) k)) 11 := by
  have e : sumN K (fun k => K.mul (pwR K I k) (nth K (C2L K u x) k)) 11 =
      (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (pwR K I 0) (R2a7Poly.C2_0 K u x))) (K.mul (pwR K I 1) (R2a7Poly.C2_1 K u x))) (K.mul (pwR K I 2) (R2a7Poly.C2_2 K u x))) (K.mul (pwR K I 3) (R2a7Poly.C2_3 K u x))) (K.mul (pwR K I 4) (R2a7Poly.C2_4 K u x))) (K.mul (pwR K I 5) (R2a7Poly.C2_5 K u x))) (K.mul (pwR K I 6) (R2a7Poly.C2_6 K u x))) (K.mul (pwR K I 7) (R2a7Poly.C2_7 K u x))) (K.mul (pwR K I 8) (R2a7Poly.C2_8 K u x))) (K.mul (pwR K I 9) (R2a7Poly.C2_9 K u x))) (K.mul (pwR K I 10) (R2a7Poly.C2_10 K u x))) := rfl
  rw [R2a7Poly.lk2, e]
  generalize pwR K I 0 = i0
  generalize pwR K I 1 = i1
  generalize pwR K I 2 = i2
  generalize pwR K I 3 = i3
  generalize pwR K I 4 = i4
  generalize pwR K I 5 = i5
  generalize pwR K I 6 = i6
  generalize pwR K I 7 = i7
  generalize pwR K I 8 = i8
  generalize pwR K I 9 = i9
  generalize pwR K I 10 = i10
  generalize R2a7Poly.C2_0 K u x = c0
  generalize R2a7Poly.C2_1 K u x = c1
  generalize R2a7Poly.C2_2 K u x = c2
  generalize R2a7Poly.C2_3 K u x = c3
  generalize R2a7Poly.C2_4 K u x = c4
  generalize R2a7Poly.C2_5 K u x = c5
  generalize R2a7Poly.C2_6 K u x = c6
  generalize R2a7Poly.C2_7 K u x = c7
  generalize R2a7Poly.C2_8 K u x = c8
  generalize R2a7Poly.C2_9 K u x = c9
  generalize R2a7Poly.C2_10 K u x = c10
  lib_ring

end R2a7Asm8

#print axioms R2a7Asm8.pw1
#print axioms R2a7Asm8.start_eq
#print axioms R2a7Asm8.head8
#print axioms R2a7Asm8.getD_nn
#print axioms R2a7Asm8.C1_nn
#print axioms R2a7Asm8.C2_nn
#print axioms R2a7Asm8.lk1s
#print axioms R2a7Asm8.lk2s

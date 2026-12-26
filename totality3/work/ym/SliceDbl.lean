/-
  ym/SliceDbl — T45, CL1-b3, step 4b, route 3: the trace of a power of a symmetric kernel at twice the time.
    gram       K_(2(n+1))(x, y) = ∫ K_(n+1)(x, z) K_(n+1)(y, z) dz
    minor      **K_(2(n+1))(x, y)² ≤ K_(2(n+1))(x, x) K_(2(n+1))(y, y)**
    tr_dbl     **tr K_(4(n+1)) ≤ (tr K_(2(n+1)))²**
    sec_dbl    the same in each flux sector: 2 Z_(2t) ≤ Z_t² for Z = Z_t + s Z^c_t, t = 2(n+1)
  Together with the log-convexity of ym/SliceFlux this is what a list of nonnegative eigenvalues would give (ym/FluxSpec), without a
  spectral theorem.  Lean 4 core only, no axioms.
-/
import ym.SliceFlux

namespace SliceDbl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)

/-- the row of x as a function of z -/
def rw1 (S : Nat) (A : MP) (x : Cf) : MP := fz S x (pk S 2 1 0 A)

theorem rw1_val (S : Nat) (A : MP) (x z : Cf) (hx : x.length = S) (hz : z.length = S) : evC SU2.N (rw1 S A x) z = evC SU2.N A (cat [x, z]) := by
  have p : evC SU2.N (pk S 2 1 0 A) (z ++ (x ++ [])) = _ := pk_val S [z, x] 1 0 A (bk_cons hz (bk_cons hx (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hx hz
  rw [apnil] at p
  exact (fz_val S x z _ hz).trans p

section
variable (S : Nat) (V : MP) (hV : Sy S V)

include hV in
theorem gram (n : Nat) (x y : Cf) (hx : x.length = S) (hy : y.length = S) (ux : UC x) (uy : UC y) :
    evC SU2.N (kp S V (n + n + 1)) (cat [x, y]) = integN SU2 haarSU2 S (mpMul (rw1 S (kp S V n) x) (rw1 S (kp S V n) y)) := by
  refine (kp_add S V n n x y hx hy ux uy).trans ((iL_fz S _ _).trans (int_eq S _ _ (fun z hz uz => ?_)))
  rw [fz_val S _ z _ hz, cmp_in S _ _ z x y hz hx hy, evC_mul SU2, rw1_val S _ x z hx hz, rw1_val S _ y z hy hz, kp_sym S V hV n z y hz hy uz uy]
  rfl

include hV in
/-- **the two by two minors** -/
theorem minor (n : Nat) (x y : Cf) (hx : x.length = S) (hy : y.length = S) (ux : UC x) (uy : UC y) :
    ratO.le (ratR.mul (evC SU2.N (kp S V (n + n + 1)) (cat [x, y])) (evC SU2.N (kp S V (n + n + 1)) (cat [x, y])))
      (ratR.mul (evC SU2.N (kp S V (n + n + 1)) (cat [x, x])) (evC SU2.N (kp S V (n + n + 1)) (cat [y, y]))) := by
  rw [gram S V hV n x y hx hy ux uy, gram S V hV n x x hx hx ux ux, gram S V hV n y y hy hy uy uy]
  exact IntCS.int_cs S _ _

/-- the integral of a product of functions of the two blocks -/
theorem int_two (A : MP) : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 1 A) (pk S 2 0 0 A)) = ratR.mul (tr S A) (tr S A) := by
  have p2 : ∀ (z y : Cf) (i : Nat) (hi : i < 2), z.length = S → y.length = S → (nb [z, y] i).length = S →
      evC SU2.N (pk S 2 i i A) (z ++ y) = evC SU2.N A (cat [nb [z, y] i, nb [z, y] i]) := fun z y i hi hz hy h => by
    have p : evC SU2.N (pk S 2 i i A) (z ++ (y ++ [])) = _ := pk_val S [z, y] i i A (bk_cons hz (bk_cons hy (bk_nil S))) hi hi h h
    rw [apnil] at p
    exact p
  rw [int_iL S S, int_eq S _ (mpScale (tr S A) [] (pk S 1 0 0 A)) (fun y hy uy => ?_), HaarGenS.integN_scale]
  · rfl
  · rw [iL_mul S (pk S 2 1 1 A) _ y (evC SU2.N A (cat [y, y])) (fun z hz _ => p2 z y 1 (Nat.lt_succ_self 1) hz hy hy), HaarGenE.evC_scale0 SU2, pk1 S A y hy]
    refine (ratR.mul_comm _ _).trans (congrArg (fun t => ratR.mul t _) ?_)
    rw [iL_fz]
    refine int_eq S _ _ (fun z hz _ => ?_)
    rw [fz_val S y z _ hz, pk1 S A z hz]
    exact p2 z y 0 (Nat.succ_pos 1) hz hy hz

include hV in
/-- **the trace at twice the time** -/
theorem tr_dbl (n : Nat) : ratO.le (tr S (kp S V (n + n + 1 + (n + n + 1) + 1))) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1)))) := by
  rw [tr_ext S _ _ (kp_add S V (n + n + 1) (n + n + 1)), tr_cmp S _ _ (kp_sym S V hV (n + n + 1)), ← int_two S (kp S V (n + n + 1))]
  refine int_mono (S + S) _ _ (fun c hc uc => ?_)
  obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c hc uc
  have a := minor S V hV n x y hx hy ux uy
  have b2 : Bk S [x, y] := bk_cons hx (bk_cons hy (bk_nil S))
  have ec : c = cat [x, y] := by
    show c = x ++ (y ++ [])
    rw [apnil]
    exact e
  have p1 := pk_val S [x, y] 1 1 (kp S V (n + n + 1)) b2 (Nat.lt_succ_self 1) (Nat.lt_succ_self 1) hy hy
  have p0 := pk_val S [x, y] 0 0 (kp S V (n + n + 1)) b2 (Nat.succ_pos 1) (Nat.succ_pos 1) hx hx
  rw [evC_mul SU2, evC_mul SU2, ec]
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  exact (ratR.mul_comm _ _).trans ((congrArg (fun t => ratR.mul t _) p1.symm).trans (congrArg (ratR.mul _) p0.symm))

end

section
variable (S : Nat) (V U : MP) (s : Q)

/-- **both flux sectors at twice the time** -/
theorem sec_dbl (hs : ratR.mul s s = ratR.one) (hV : Sy S V) (hU : Sy S U) (hUU : VE S (cmp S U U) (cmp S V V)) (hUV : VE S (cmp S U V) (cmp S V U)) (n : Nat) :
    ratO.le (ratR.add (Zs S V U s (n + n + 1 + (n + n + 1))) (Zs S V U s (n + n + 1 + (n + n + 1)))) (ratR.mul (Zs S V U s (n + n)) (Zs S V U s (n + n))) := by
  have a := UVRec.to_sub ratR ratO _ _ (tr_dbl S _ (sy_sec S V U s hV hU) n)
  rw [tr_sec S V U s hs hUU hUV (n + n + 1 + (n + n + 1)), tr_sec S V U s hs hUU hUV (n + n)] at a
  have e : p2 (n + n + 1 + (n + n + 1)) = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (p2 (n + n)) (p2 (n + n))) := by
    rw [p2_mul, show n + n + 1 + (n + n + 1) = n + n + (n + n) + 1 + 1 by lib_nat]
    rfl
  rw [e] at a
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ (HomPos.pos_mul _ _ (p2_pos (n + n)) (p2_pos (n + n))) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  generalize Zs S V U s (n + n + 1 + (n + n + 1)) = x
  generalize Zs S V U s (n + n) = y
  generalize p2 (n + n) = q
  lib_ring

end

end SliceDbl

#print axioms SliceDbl.gram
#print axioms SliceDbl.minor
#print axioms SliceDbl.int_two
#print axioms SliceDbl.tr_dbl
#print axioms SliceDbl.sec_dbl

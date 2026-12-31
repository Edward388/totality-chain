/-
  ym/PlaqMom — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14q): **the moments of one plaquette, uniformly in the volume**.
    root   from the 2^k-th powers of two sequences to the sequences, in the limit
    mom    **(β^m / m!) ⟨(1 − w)^m⟩ ≤ ((κ + 1)²)^16 Z in the limit, for every m, every κ ≥ 96 β and every box with sides 2^ka, 2^kb, 2^(kc+1), 2^(kd+1), all at least 2**
  Here w is the plaquette of the plane (0, 1) at the site (0, 0, 1, 1), ⟨ ⟩ is not normalised and Z = ⟨1⟩.  So the m-th moment is at most (κ + 1)^32 m! / β^m: the constant does not
  depend on the volume, on the shape of the box or on the order of truncation.  It is ym/ChessFour with ym/ChessTop, and the 2^K-th root, where 2^K is the number of the filled plaquettes
  and the number of the links is 16 · 2^K.  The other planes follow by ym/GridLst and are not written here.
  The mean value m = 1 is weaker than ym/PlaqOne; the use is for large m.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessTop

namespace PlaqMom

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LimLe GSeq
open UVRec (to_sub of_cert nn_add)
open LinkIntegral (pwR)
open SU2Char (cN)
open GBox (nG)
open BoxDbl (b2)
open FluxSwap (s0 s0_ab)
open ChessWord (p2 sq sq_nn)
open ChessChn (Ch N0)
open ChessBox (sq_ml sq_bd)
open ChessEvn (qe qe_bd qe_nn qe_lo)
open ChessFour (Gq Zq four)
open ChessTop (cc En fill)
open GridLst
open GridSum

/-! ## roots -/

theorem root1 (x y : Sq) (y1 : ∀ q, ratO.le ratR.one (y q)) (h : Le (fun q => ratR.mul (x q) (x q)) (fun q => ratR.mul (y q) (y q))) : Le x y := fun δ hδ => by
  obtain ⟨m, k⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have a := k i
  have b := y1 (m + i)
  revert a b
  show ratO.le (ratR.mul (x (m + i)) (x (m + i))) (ratR.add (ratR.mul (y (m + i)) (y (m + i))) δ) → _
  generalize x (m + i) = u
  generalize y (m + i) = v
  intro a b
  have v0 := ratO.le_trans _ _ _ ExpBump.o1 b
  refine PolyLoss.rtQ _ _ (nn_add ratR ratO _ _ v0 hδ.1) (ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _
    (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ b) hδ.1) (ratO.mul_nonneg _ _ v0 hδ.1)) (ratO.mul_nonneg _ _ hδ.1 hδ.1)) (by lib_ring)))

theorem sq_1 (y : Q) (h : ratO.le ratR.one y) : ∀ k, ratO.le ratR.one (sq y k)
  | 0 => h
  | k + 1 => ExpSwap.ge1 _ _ (sq_1 y h k) (sq_1 y h k)

/-- **the 2^k-th root** -/
theorem root (x y : Sq) (y1 : ∀ q, ratO.le ratR.one (y q)) : ∀ k, Le (fun q => sq (x q) k) (fun q => sq (y q) k) → Le x y
  | 0, h => h
  | k + 1, h => root x y y1 k (root1 _ _ (fun q => sq_1 _ (y1 q) k) h)

/-! ## numbers -/

theorem p2_add (i : Nat) : ∀ j, p2 (i + j) = p2 i * p2 j
  | 0 => by
    show p2 i = p2 i * 1
    lib_nat
  | j + 1 => by
    show p2 (i + j) + p2 (i + j) = p2 i * (p2 j + p2 j)
    rw [p2_add i j]
    lib_nat

theorem pw_p2 (x : Q) : ∀ k, pwR ratR x (p2 k) = sq x k
  | 0 => ratR.one_mul _
  | k + 1 => by
    show pwR ratR x (p2 k + p2 k) = ratR.mul (sq x k) (sq x k)
    rw [FamLim.pw_addQ, pw_p2 x k]

theorem bd_c (c : Q) (h : ratO.le ratR.zero c) : Bd (fun _ => c) := ⟨c, h, fun _ => TrunProd.ab_self _ h⟩

section
variable (g : Q) (hg : ratO.le ratR.zero g) (m : Nat) (a b c d ka kb kc kd : Nat)
  (ha : p2 ka = a + 1) (hb : p2 kb = b + 1) (hc : p2 kc + p2 kc = c + 1) (hd : p2 kd + p2 kd = d + 1) (hs : GSeq.Big (a + 1, b + 1, c + 1, d + 1))

include ha hb hc hd in
/-- the number of the links -/
theorem links : nG (a + 1, b + 1, c + 1, d + 1) = 16 * p2 (kd + kc + kb + ka) := by
  show (a + 1) * (b + 1) * (c + 1) * (d + 1) * 4 = _
  rw [← ha, ← hb, ← hc, ← hd, p2_add, p2_add, p2_add]
  generalize p2 ka = x
  generalize p2 kb = y
  generalize p2 kc = z
  generalize p2 kd = t
  lib_nat

/-- the number of the plaquettes -/
theorem plaqs : En (rng 0 (p2 ka)) (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) (0, 1) = p2 (kd + kc + kb + ka) := by
  unfold En
  rw [gr_len, rng_len, rng_len, ods_len, ods_len, p2_add, p2_add, p2_add]
  generalize p2 ka = x
  generalize p2 kb = y
  generalize p2 kc = z
  generalize p2 kd = t
  lib_nat

include hg ha hb hc hd hs in
/-- **the moments of one plaquette** -/
theorem mom (κ : Nat) (hκ : ratO.le (ratR.mul (b2 g) (cN ratR 96)) (cN ratR κ)) :
    Le (fun q => ratR.mul (cc (b2 g) m) (Gq g m a b c d [0] [0] [1] [1] q)) (fun q => ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) (Zq g a b c d q)) := by
  have f1 := four g hg m a b c d ka kb kc kd ha hb hc hd hs
  have xr := ChessFour.ar a ka ha
  have yr := ChessFour.ar b kb hb
  have zo := ChessFour.ao c kc hc
  have td := ChessFour.ao d kd hd
  have v1 : Cv (rng 0 (p2 ka)) (a + 1) := by
    rw [← ha]
    exact cv_rng _
  have v2 : Cv (rng 0 (p2 kb)) (b + 1) := by
    rw [← hb]
    exact cv_rng _
  have v3 : Cv (ods 0 (p2 kc)) (c + 1) := by
    rw [← hc]
    exact cv_ods _
  have v4 : Cv (ods 0 (p2 kd)) (d + 1) := by
    rw [← hd]
    exact cv_ods _
  have f2 := fill (a + 1) (b + 1) (c + 1) d g hg m _ _ _ _ v1 v2 v3 v4 xr yr zo td (0, 1) ChessFour.h01 κ hκ
  rw [plaqs, links a b c d ka kb kc kd ha hb hc hd, FamLim.pw_mulQ, pw_p2, pw_p2] at f2
  have Bz : Bd (Zq g a b c d) := qe_bd (a + 1, b + 1, c + 1) d g s0 hg s0_ab [] (fun _ h => nomatch h)
  have lo : ∀ q, ratO.le ratR.one (Zq g a b c d q) := qe_lo (a + 1, b + 1, c + 1) d g s0 hs
  have z0 : N0 (Zq g a b c d) := fun q => ratO.le_trans _ _ _ ExpBump.o1 (lo q)
  have c0 : ratO.le ratR.zero (cc (b2 g) m) := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn m) (ExpBump.pw0 _ (BoxDbl.b2_nn g hg) m)
  have n1 : ratO.le ratR.one (cN ratR ((κ + 1) * (κ + 1))) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by decide : ratR.one = cN ratR 1))
    (SU2CharExp.cN_mono ratR ratO ExpBump.o1 1 ((κ + 1) * (κ + 1)) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le κ)) (Nat.succ_le_succ (Nat.zero_le κ))))
  have B1 : ratO.le ratR.one (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) := by
    have b := Count.pw_mono ratR ratO ExpBump.o1 _ n1 0 16
    exact b
  refine root _ _ (fun q => ExpSwap.ge1 _ _ B1 (lo q)) (kd + kc + kb + ka) ?_
  have g1 := le_mul _ _ (fun _ => sq (cc (b2 g) m) (kd + kc + kb + ka)) (bd_c _ (sq_nn _ c0 _)) (fun _ => sq_nn _ c0 _) f1
  have g2 := le_mul _ _ (fun q => sq (Zq g a b c d q) (kd + kc + kb + ka)) (sq_bd _ Bz _) (fun q => sq_nn _ (z0 q) _) f2
  refine le_cancel _ _ (Zq g a b c d) ratR.one LimLe.one_pos lo (le_tran _ _ _ (ChessChn.le_cg _ _ _ _ g1 (fun q => ?_) (fun q => rfl)) (ChessChn.le_cg _ _ _ _ g2 (fun q => ?_) (fun q => ?_)))
  · show ratR.mul (Zq g a b c d q) (sq (ratR.mul (cc (b2 g) m) (Gq g m a b c d [0] [0] [1] [1] q)) (kd + kc + kb + ka)) = _
    rw [sq_ml]
    generalize sq (cc (b2 g) m) (kd + kc + kb + ka) = x1
    generalize sq (Gq g m a b c d [0] [0] [1] [1] q) (kd + kc + kb + ka) = x2
    generalize Zq g a b c d q = x3
    lib_ring
  · show ratR.mul (sq (cc (b2 g) m) (kd + kc + kb + ka)) (ratR.mul (Gq g m a b c d (rng 0 (p2 ka)) (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) q) (sq (Zq g a b c d q) (kd + kc + kb + ka))) =
      ratR.mul (sq (Zq g a b c d q) (kd + kc + kb + ka)) (ratR.mul (sq (cc (b2 g) m) (kd + kc + kb + ka)) (Gq g m a b c d (rng 0 (p2 ka)) (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) q))
    generalize sq (cc (b2 g) m) (kd + kc + kb + ka) = x1
    generalize sq (Zq g a b c d q) (kd + kc + kb + ka) = x2
    generalize Gq g m a b c d (rng 0 (p2 ka)) (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) q = x3
    lib_ring
  · show ratR.mul (Zq g a b c d q) (sq (ratR.mul (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) (Zq g a b c d q)) (kd + kc + kb + ka)) =
      ratR.mul (sq (Zq g a b c d q) (kd + kc + kb + ka)) (ratR.mul (sq (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) (kd + kc + kb + ka)) (Zq g a b c d q))
    rw [sq_ml]
    generalize sq (pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16) (kd + kc + kb + ka) = x1
    generalize sq (Zq g a b c d q) (kd + kc + kb + ka) = x2
    generalize Zq g a b c d q = x3
    lib_ring
end

end PlaqMom
#print axioms PlaqMom.root1
#print axioms PlaqMom.sq_1
#print axioms PlaqMom.root
#print axioms PlaqMom.p2_add
#print axioms PlaqMom.pw_p2
#print axioms PlaqMom.bd_c
#print axioms PlaqMom.links
#print axioms PlaqMom.plaqs
#print axioms PlaqMom.mom

/-
  ym/ChessFour — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14m): the chessboard inequality in the four directions.
  The box has the sides 2^ka, 2^kb in the directions 0, 1 and 2^(kc+1), 2^(kd+1) in the directions 2, 3, all at least 2; the plaquettes lie in the plane (0, 1).
    q2, q3, q4   the grid read with each direction as the last one
    four         **with ⟨ ⟩ the insertion of products of defects at even orders of truncation, ⟨s^m at (0,0,1,1)⟩^(2^K) ⟨ ⟩ ≤ ⟨s^m at every site with odd coordinates 2 and 3⟩ ⟨ ⟩^(2^K)
                 in the limit, K = kd + kc + kb + ka**
  So the m-th moment of the defect of one plaquette is at most the 2^K-th root of the mean of a product over a quarter of the sites, at every coupling.  The number 2^K is the number of
  the factors.  The size of the filled mean is not treated here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridLst

namespace ChessFour

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrFlux LimLe GSeq
open TwistBox (St pls)
open GBox
open BoxDbl (b2)
open FluxSwap (s0 s0_ab)
open ObsSwap (Oz OkS)
open ChessWord (p2)
open ChessChn (Ch N0 comb)
open ChessEvn (qe qe_bd qe_nn qe_lo ch_qe)
open GridLst

section
variable (g : Q) (hg : ratO.le ratR.zero g) (m a b c d : Nat) (X Y Z T : List Nat)

theorem h01 : (0, 1) ∈ pls := TrIns.p6 _ InsSwap.j01
theorem h02 : (0, 2) ∈ pls := TrIns.p6 _ InsSwap.j02
theorem h03 : (0, 3) ∈ pls := TimeIns.p_mem 0 (Nat.succ_pos _)
theorem h13 : (1, 3) ∈ pls := TimeIns.p_mem 1 (Nat.succ_lt_succ (Nat.succ_pos _))
theorem h23 : (2, 3) ∈ pls := TimeIns.p_mem 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))

section
variable (hX : Al X a) (hY : Al Y b) (hZ : Al Z c) (hT : Al T d)
include hX hY hZ hT

theorem q2 (q : Nat) : Dq g (a, b, c, d) (gr m X Y Z T (0, 1)) q = Dq g (a, b, d, c) (gr m X Y T Z (0, 1)) q := sw23 g m a b c d X Y Z T (0, 1) hX hY hZ hT h01 q

theorem q3 (q : Nat) : Dq g (a, b, c, d) (gr m X Y Z T (0, 1)) q = Dq g (a, d, c, b) (gr m X T Z Y (0, 3)) q :=
  (q2 g m a b c d X Y Z T hX hY hZ hT q).trans ((sw12 g m a b d c X Y T Z (0, 1) hX hY hT hZ h01 q).trans (sw23 g m a d b c X T Y Z (0, 2) hX hT hY hZ h02 q))

theorem q4 (q : Nat) : Dq g (a, b, c, d) (gr m X Y Z T (0, 1)) q = Dq g (d, c, b, a) (gr m T Z Y X (2, 3)) q :=
  (q3 g m a b c d X Y Z T hX hY hZ hT q).trans ((sw01 g m a d c b X T Z Y (0, 3) hX hT hZ hY h03 q).trans
    ((sw12 g m d a c b T X Z Y (1, 3) hT hX hZ hY h13 q).trans (sw23 g m d c a b T Z X Y (2, 3) hT hZ hX hY h23 q)))
end

theorem n2 (q : Nat) : Dq g (a, b, c, d) [] q = Dq g (a, b, d, c) [] q := nl23 g a b c d q
theorem n3 (q : Nat) : Dq g (a, b, c, d) [] q = Dq g (a, d, c, b) [] q := (nl23 g a b c d q).trans ((nl12 g a b d c q).trans (nl23 g a d b c q))
theorem n4 (q : Nat) : Dq g (a, b, c, d) [] q = Dq g (d, c, b, a) [] q :=
  (n3 g a b c d q).trans ((nl01 g a d c b q).trans ((nl12 g d a c b q).trans (nl23 g d c a b q)))
end

section
variable (g : Q) (hg : ratO.le ratR.zero g) (m : Nat) (a b c d ka kb kc kd : Nat)
  (ha : p2 ka = a + 1) (hb : p2 kb = b + 1) (hc : p2 kc + p2 kc = c + 1) (hd : p2 kd + p2 kd = d + 1) (hs : Big (a + 1, b + 1, c + 1, d + 1))

/-- the insertion of the grid at even orders -/
def Gq (X Y Z T : List Nat) : Sq := qe (a + 1, b + 1, c + 1) d g s0 (gr m X Y Z T (0, 1))
/-- the partition function -/
def Zq : Sq := qe (a + 1, b + 1, c + 1) d g s0 []

include hg in
/-- to even orders -/
theorem up (X Y Z T X' Y' Z' T' : List Nat) (k : Nat) (hX : Al X (a + 1)) (hY : Al Y (b + 1)) (hZ : Al Z (c + 1)) (hT : Al T (d + 1))
    (hX' : Al X' (a + 1)) (hY' : Al Y' (b + 1)) (hZ' : Al Z' (c + 1)) (hT' : Al T' (d + 1))
    (h : Ch (Dq g (a + 1, b + 1, c + 1, d + 1) (gr m X Y Z T (0, 1))) (Dq g (a + 1, b + 1, c + 1, d + 1) (gr m X' Y' Z' T' (0, 1))) (Dq g (a + 1, b + 1, c + 1, d + 1) []) k) :
    Ch (Gq g m a b c d X Y Z T) (Gq g m a b c d X' Y' Z' T') (Zq g a b c d) k := by
  have o := ok_gr m (a + 1) (b + 1) (c + 1) (d + 1) X Y Z T (0, 1) hX hY hZ hT h01
  have o' := ok_gr m (a + 1) (b + 1) (c + 1) (d + 1) X' Y' Z' T' (0, 1) hX' hY' hZ' hT' h01
  exact ch_qe (a + 1, b + 1, c + 1) d g s0 hg s0_ab _ _ o o' k
    (ch_cg _ _ _ _ _ _ k h (fun q => in_dq (a + 1, b + 1, c + 1) d g _ o q) (fun q => in_dq (a + 1, b + 1, c + 1) d g _ o' q) (fun q => in_dq (a + 1, b + 1, c + 1) d g [] (fun _ h => nomatch h) q))

theorem a0 (n : Nat) : Al [0] (n + 1) := al_rng (n + 1) 1 0 (Nat.succ_le_succ (Nat.zero_le n))
theorem a1 (n k : Nat) (h : p2 k + p2 k = n + 1) : Al [1] (n + 1) := by
  obtain ⟨r, e⟩ := ChessWord.p2_s k
  refine al_ods (n + 1) 1 0 ?_
  rw [← h, e, show r + 1 + (r + 1) = 0 + (1 + 1) + (r + r) by lib_nat]
  exact Nat.le_add_right _ _
theorem ar (n k : Nat) (h : p2 k = n + 1) : Al (rng 0 (p2 k)) (n + 1) := al_rng _ _ _ (by
  rw [Nat.zero_add, h]
  exact Nat.le_refl _)
theorem ao (n k : Nat) (h : p2 k + p2 k = n + 1) : Al (ods 0 (p2 k)) (n + 1) := al_ods _ _ _ (by
  rw [Nat.zero_add, h]
  exact Nat.le_refl _)

include hg ha hb hc hd hs in
/-- **the chessboard inequality in the four directions** -/
theorem four : Ch (Gq g m a b c d [0] [0] [1] [1]) (Gq g m a b c d (rng 0 (p2 ka)) (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd))) (Zq g a b c d) (kd + kc + kb + ka) := by
  have x0 := a0 a
  have y0 := a0 b
  have z1 := a1 c kc hc
  have t1 := a1 d kd hd
  have xr := ar a ka ha
  have yr := ar b kb hb
  have zo := ao c kc hc
  have td := ao d kd hd
  have s1 := up g hg m a b c d [0] [0] [1] [1] [0] [0] [1] (ods 0 (p2 kd)) kd x0 y0 z1 t1 x0 y0 z1 td (fs g hg m (a + 1) (b + 1) (c + 1) d [0] [0] [1] x0 y0 z1 (0, 1) InsSwap.j01 kd hd)
  have s2 := up g hg m a b c d [0] [0] [1] (ods 0 (p2 kd)) [0] [0] (ods 0 (p2 kc)) (ods 0 (p2 kd)) kc x0 y0 z1 td x0 y0 zo td
    (ch_cg _ _ _ _ _ _ kc (fs g hg m (a + 1) (b + 1) (d + 1) c [0] [0] (ods 0 (p2 kd)) x0 y0 td (0, 1) InsSwap.j01 kc hc)
      (q2 g m _ _ _ _ _ _ _ _ x0 y0 z1 td) (q2 g m _ _ _ _ _ _ _ _ x0 y0 zo td) (n2 g _ _ _ _))
  have s3 := up g hg m a b c d [0] [0] (ods 0 (p2 kc)) (ods 0 (p2 kd)) [0] (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) kb x0 y0 zo td x0 yr zo td
    (ch_cg _ _ _ _ _ _ kb (ft g hg m (a + 1) (d + 1) (c + 1) b [0] (ods 0 (p2 kd)) (ods 0 (p2 kc)) x0 td zo 0 (Nat.succ_pos _) kb hb)
      (q3 g m _ _ _ _ _ _ _ _ x0 y0 zo td) (q3 g m _ _ _ _ _ _ _ _ x0 yr zo td) (n3 g _ _ _ _))
  have s4 := up g hg m a b c d [0] (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) (rng 0 (p2 ka)) (rng 0 (p2 kb)) (ods 0 (p2 kc)) (ods 0 (p2 kd)) ka x0 yr zo td xr yr zo td
    (ch_cg _ _ _ _ _ _ ka (ft g hg m (d + 1) (c + 1) (b + 1) a (ods 0 (p2 kd)) (ods 0 (p2 kc)) (rng 0 (p2 kb)) td zo yr 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))) ka ha)
      (q4 g m _ _ _ _ _ _ _ _ x0 yr zo td) (q4 g m _ _ _ _ _ _ _ _ xr yr zo td) (n4 g _ _ _ _))
  have B : ∀ X Y Z T, Al X (a + 1) → Al Y (b + 1) → Al Z (c + 1) → Al T (d + 1) → Bd (Gq g m a b c d X Y Z T) := fun X Y Z T hX hY hZ hT =>
    qe_bd (a + 1, b + 1, c + 1) d g s0 hg s0_ab _ (ok_gr m _ _ _ _ X Y Z T (0, 1) hX hY hZ hT h01)
  have P : ∀ X Y Z T, Al X (a + 1) → Al Y (b + 1) → Al Z (c + 1) → Al T (d + 1) → N0 (Gq g m a b c d X Y Z T) := fun X Y Z T hX hY hZ hT =>
    qe_nn (a + 1, b + 1, c + 1) d g s0 s0_ab _ (ok_gr m _ _ _ _ X Y Z T (0, 1) hX hY hZ hT h01)
  have Bz : Bd (Zq g a b c d) := qe_bd (a + 1, b + 1, c + 1) d g s0 hg s0_ab [] (fun _ h => nomatch h)
  have lo : ∀ q, ratO.le ratR.one (Zq g a b c d q) := qe_lo (a + 1, b + 1, c + 1) d g s0 hs
  have i1 := B _ _ _ _ x0 y0 z1 t1
  have j1 := P _ _ _ _ x0 y0 z1 t1
  have r2 := comb _ _ _ _ i1 (B _ _ _ _ x0 y0 z1 td) Bz j1 (P _ _ _ _ x0 y0 z1 td) _ LimLe.one_pos lo kd kc s1 s2
  have r3 := comb _ _ _ _ i1 (B _ _ _ _ x0 y0 zo td) Bz j1 (P _ _ _ _ x0 y0 zo td) _ LimLe.one_pos lo (kd + kc) kb r2 s3
  exact comb _ _ _ _ i1 (B _ _ _ _ x0 yr zo td) Bz j1 (P _ _ _ _ x0 yr zo td) _ LimLe.one_pos lo (kd + kc + kb) ka r3 s4
end

end ChessFour
#print axioms ChessFour.h01
#print axioms ChessFour.h02
#print axioms ChessFour.h03
#print axioms ChessFour.h13
#print axioms ChessFour.h23
#print axioms ChessFour.q2
#print axioms ChessFour.q3
#print axioms ChessFour.q4
#print axioms ChessFour.n2
#print axioms ChessFour.n3
#print axioms ChessFour.n4
#print axioms ChessFour.up
#print axioms ChessFour.a0
#print axioms ChessFour.a1
#print axioms ChessFour.ar
#print axioms ChessFour.ao
#print axioms ChessFour.four

/-
  stmt/clay/SU2Dec — T45C-b5d: decoding a point of SU(2) (GaugeGrp form).  If g is a point of SU2 (InG: Cauchy entries,
  the ten equations of unitarity and det = 1 tend to 0 at g) then g is the quaternion matrix of its first row,
      g ≈ quatM a b c d  with  a² + b² + c² + d² ≈ 1        (su2_dec; a + i b = g00, c + i d = g01).
  Each equation is evaluated at the approximations by an MPNorm kernel check (val, ev_k), and the identity
      adj g − g* = −(g* g − I) adj g + g* (det g − 1)
  (four real components, lib_ring) sends g11 − conj g00 and −g10 − conj g01 to 0 (products of Cauchy entries and
  vanishing defects; HalfPt.zmul).  Lean 4 core only, no axioms.
-/
import stmt.clay.InGSU2
import stmt.clay.UnitRep

namespace Open.YangMillsC.SU2Dec

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.CoefT Open.YangMillsC.TanSU2
  Open.YangMillsC.SmoothSU2 LibRing LibCauchy Open.YangMillsC.Normalize Open.YangMillsC.RMAlg Open.YangMillsC.HalfPt
  Open.YangMillsC.UnitRep

/-! ## the eight real coordinates of a 2 x 2 matrix -/

def ga (g : RM) (n : Nat) : Q := (g 0 0).1 n
def gb (g : RM) (n : Nat) : Q := (g 0 0).2 n
def gc (g : RM) (n : Nat) : Q := (g 0 1).1 n
def gd (g : RM) (n : Nat) : Q := (g 0 1).2 n
def gp (g : RM) (n : Nat) : Q := (g 1 0).1 n
def gq (g : RM) (n : Nat) : Q := (g 1 0).2 n
def gr (g : RM) (n : Nat) : Q := (g 1 1).1 n
def gt (g : RM) (n : Nat) : Q := (g 1 1).2 n

/-- the coordinates as a valuation of the variables 0 .. 7 -/
def xg (g : RM) (n : Nat) (v : Nat) : Q :=
  cond (Nat.beq v 0) (ga g n) (cond (Nat.beq v 1) (gb g n) (cond (Nat.beq v 2) (gc g n) (cond (Nat.beq v 3) (gd g n) (cond (Nat.beq v 4) (gp g n) (cond (Nat.beq v 5) (gq g n) (cond (Nat.beq v 6) (gr g n) (gt g n)))))))

theorem pt_g (g : RM) (n v : Nat) (hv : Nat.blt v 8 = true) : ptAt 2 g n v = xg g n v := by
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 0 0).1 n)) = (g 0 0).1 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 0 0).2 n)) = (g 0 0).2 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 0 1).1 n)) = (g 0 1).1 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 0 1).2 n)) = (g 0 1).2 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 1 0).1 n)) = (g 1 0).1 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 1 0).2 n)) = (g 1 0).2 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 1 1).1 n)) = (g 1 1).1 n; exact evP_C _ _
  | succ v =>
  cases v with
  | zero => show evP (fun _ => zeroQ) (mpC ((g 1 1).2 n)) = (g 1 1).2 n; exact evP_C _ _
  | succ v =>
  exact Bool.noConfusion (show false = true from hv)

/-- one equation, evaluated by a kernel normal-form check -/
theorem val (g : RM) (n k : Nat) (p : MP) (hb : allBelowB 8 (nthL SU2.all k) = true)
    (hc : Norm.check (nthL SU2.all k) p = true) : evP (ptAt 2 g n) (nthL SU2.all k) = evP (xg g n) p := by
  rw [evP_congrB _ _ (fun v hv => pt_g g n v hv) _ (allBelowB_ok 8 _ hb)]
  exact Norm.sound _ _ hc _

theorem rabs_eq (s : RS) (h : RAbsLe s zeroQ) : REq s z0 := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ?_⟩
  have h2 : Close ratR ratPos (ratR.add ratR.zero e) (s n) ratR.zero := hN n hn
  rw [show ratR.add ratR.zero e = e by lib_ring] at h2
  exact h2

/-- defect 0 -/
def e0 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (ga g n) (ga g n)) (ratR.add (ratR.mul (gb g n) (gb g n)) (ratR.add (ratR.mul (gp g n) (gp g n)) (ratR.add (ratR.mul (gq g n) (gq g n)) (ratR.neg ratR.one)))))

theorem ev0 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 0) = e0 g n := by
  rw [val g n 0 [(oneQ, [0, 0]), (oneQ, [1, 1]), (oneQ, [4, 4]), (oneQ, [5, 5]), (negQ oneQ, [])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (ga g n) (ratR.mul (ga g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gb g n) (ratR.mul (gb g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gp g n) (ratR.mul (gp g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gq g n) (ratR.mul (gq g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) ratR.one) ratR.zero))))) = e0 g n
  unfold e0; lib_ring

theorem zd0 (g : RM) (hg : InG SU2 g) : REq (fun n => e0 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev0 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 0 (by decide +kernel))))

/-- defect 2 -/
def e2 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (ga g n) (gc g n)) (ratR.add (ratR.mul (gb g n) (gd g n)) (ratR.add (ratR.mul (gp g n) (gr g n)) (ratR.mul (gq g n) (gt g n)))))

theorem ev2 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 2) = e2 g n := by
  rw [val g n 2 [(oneQ, [0, 2]), (oneQ, [1, 3]), (oneQ, [4, 6]), (oneQ, [5, 7])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (ga g n) (ratR.mul (gc g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gb g n) (ratR.mul (gd g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gp g n) (ratR.mul (gr g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gq g n) (ratR.mul (gt g n) ratR.one))) ratR.zero)))) = e2 g n
  unfold e2; lib_ring

theorem z2 (g : RM) (hg : InG SU2 g) : REq (fun n => e2 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev2 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 2 (by decide +kernel))))

/-- defect 3 -/
def e3 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (ga g n) (gd g n)) (ratR.add (ratR.neg (ratR.mul (gb g n) (gc g n))) (ratR.add (ratR.mul (gp g n) (gt g n)) (ratR.neg (ratR.mul (gq g n) (gr g n))))))

theorem ev3 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 3) = e3 g n := by
  rw [val g n 3 [(oneQ, [0, 3]), (negQ oneQ, [1, 2]), (oneQ, [4, 7]), (negQ oneQ, [5, 6])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (ga g n) (ratR.mul (gd g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gb g n) (ratR.mul (gc g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gp g n) (ratR.mul (gt g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gq g n) (ratR.mul (gr g n) ratR.one))) ratR.zero)))) = e3 g n
  unfold e3; lib_ring

theorem z3 (g : RM) (hg : InG SU2 g) : REq (fun n => e3 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev3 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 3 (by decide +kernel))))

/-- defect 4 -/
def e4 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (gc g n) (ga g n)) (ratR.add (ratR.mul (gd g n) (gb g n)) (ratR.add (ratR.mul (gr g n) (gp g n)) (ratR.mul (gt g n) (gq g n)))))

theorem ev4 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 4) = e4 g n := by
  rw [val g n 4 [(oneQ, [2, 0]), (oneQ, [3, 1]), (oneQ, [6, 4]), (oneQ, [7, 5])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (gc g n) (ratR.mul (ga g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gd g n) (ratR.mul (gb g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gr g n) (ratR.mul (gp g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gt g n) (ratR.mul (gq g n) ratR.one))) ratR.zero)))) = e4 g n
  unfold e4; lib_ring

theorem z4 (g : RM) (hg : InG SU2 g) : REq (fun n => e4 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev4 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 4 (by decide +kernel))))

/-- defect 5 -/
def e5 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (gc g n) (gb g n)) (ratR.add (ratR.neg (ratR.mul (gd g n) (ga g n))) (ratR.add (ratR.mul (gr g n) (gq g n)) (ratR.neg (ratR.mul (gt g n) (gp g n))))))

theorem ev5 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 5) = e5 g n := by
  rw [val g n 5 [(oneQ, [2, 1]), (negQ oneQ, [3, 0]), (oneQ, [6, 5]), (negQ oneQ, [7, 4])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (gc g n) (ratR.mul (gb g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gd g n) (ratR.mul (ga g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gr g n) (ratR.mul (gq g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gt g n) (ratR.mul (gp g n) ratR.one))) ratR.zero)))) = e5 g n
  unfold e5; lib_ring

theorem z5 (g : RM) (hg : InG SU2 g) : REq (fun n => e5 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev5 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 5 (by decide +kernel))))

/-- defect 6 -/
def e6 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (gc g n) (gc g n)) (ratR.add (ratR.mul (gd g n) (gd g n)) (ratR.add (ratR.mul (gr g n) (gr g n)) (ratR.add (ratR.mul (gt g n) (gt g n)) (ratR.neg ratR.one)))))

theorem ev6 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 6) = e6 g n := by
  rw [val g n 6 [(oneQ, [2, 2]), (oneQ, [3, 3]), (oneQ, [6, 6]), (oneQ, [7, 7]), (negQ oneQ, [])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (gc g n) (ratR.mul (gc g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gd g n) (ratR.mul (gd g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gr g n) (ratR.mul (gr g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gt g n) (ratR.mul (gt g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) ratR.one) ratR.zero))))) = e6 g n
  unfold e6; lib_ring

theorem z6 (g : RM) (hg : InG SU2 g) : REq (fun n => e6 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev6 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 6 (by decide +kernel))))

/-- defect 8 -/
def e8 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (ga g n) (gr g n)) (ratR.add (ratR.neg (ratR.mul (gb g n) (gt g n))) (ratR.add (ratR.neg (ratR.mul (gc g n) (gp g n))) (ratR.add (ratR.mul (gd g n) (gq g n)) (ratR.neg ratR.one)))))

theorem ev8 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 8) = e8 g n := by
  rw [val g n 8 [(oneQ, [0, 6]), (negQ oneQ, [1, 7]), (negQ oneQ, [2, 4]), (oneQ, [3, 5]), (negQ oneQ, [])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (ga g n) (ratR.mul (gr g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gb g n) (ratR.mul (gt g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gc g n) (ratR.mul (gp g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gd g n) (ratR.mul (gq g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) ratR.one) ratR.zero))))) = e8 g n
  unfold e8; lib_ring

theorem z8 (g : RM) (hg : InG SU2 g) : REq (fun n => e8 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev8 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 8 (by decide +kernel))))

/-- defect 9 -/
def e9 (g : RM) (n : Nat) : Q := (ratR.add (ratR.mul (ga g n) (gt g n)) (ratR.add (ratR.mul (gb g n) (gr g n)) (ratR.add (ratR.neg (ratR.mul (gc g n) (gq g n))) (ratR.neg (ratR.mul (gd g n) (gp g n))))))

theorem ev9 (g : RM) (n : Nat) : evP (ptAt 2 g n) (nthL SU2.all 9) = e9 g n := by
  rw [val g n 9 [(oneQ, [0, 7]), (oneQ, [1, 6]), (negQ oneQ, [2, 5]), (negQ oneQ, [3, 4])] (by decide +kernel) (by decide +kernel)]
  show (ratR.add (ratR.mul ratR.one (ratR.mul (ga g n) (ratR.mul (gt g n) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (gb g n) (ratR.mul (gr g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gc g n) (ratR.mul (gq g n) ratR.one))) (ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.mul (gd g n) (ratR.mul (gp g n) ratR.one))) ratR.zero)))) = e9 g n
  unfold e9; lib_ring

theorem z9 (g : RM) (hg : InG SU2 g) : REq (fun n => e9 g n) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => (ev9 g n).symm⟩) (rabs_eq _ (hg.2 _ (nth_mem SU2.all 9 (by decide +kernel))))
/-! ## adj g ≈ g* -/

theorem ce (g : RM) (hg : InG SU2 g) (i j : Nat) (hi : i < 2) (hj : j < 2) : RCauchy (g i j).1 ∧ RCauchy (g i j).2 := hg.1 i j hi hj

theorem l0 : 0 < 2 := Nat.succ_le_succ (Nat.zero_le 1)
theorem l1 : 1 < 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0))

/-- g11 (real part) − Re g00 → 0 -/
theorem i1 (g : RM) (hg : InG SU2 g) : REq (fun n => sub ratR (gr g n) (ga g n)) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      (try dsimp only); unfold e0 e2 e3 e8 e9 ga gb gc gd gp gq gr gt sub; lib_ring⟩)
    (zadd (zneg (zadd (zmul (ce g hg 1 1 l1 l1).1 (zd0 g hg))
        (zneg (zadd (zmul (ce g hg 1 0 l1 l0).1 (z2 g hg)) (zneg (zmul (ce g hg 1 0 l1 l0).2 (z3 g hg)))))))
      (zadd (zmul (ce g hg 0 0 l0 l0).1 (z8 g hg)) (zmul (ce g hg 0 0 l0 l0).2 (z9 g hg))))

/-- Im g11 + Im g00 → 0 -/
theorem i2 (g : RM) (hg : InG SU2 g) : REq (fun n => ratR.add (gt g n) (gb g n)) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      (try dsimp only); unfold e0 e2 e3 e8 e9 ga gb gc gd gp gq gr gt; lib_ring⟩)
    (zadd (zneg (zadd (zmul (ce g hg 1 1 l1 l1).2 (zd0 g hg))
        (zneg (zadd (zmul (ce g hg 1 0 l1 l0).2 (z2 g hg)) (zmul (ce g hg 1 0 l1 l0).1 (z3 g hg))))))
      (zadd (zmul (ce g hg 0 0 l0 l0).1 (z9 g hg)) (zneg (zmul (ce g hg 0 0 l0 l0).2 (z8 g hg)))))

/-- Re g10 + Re g01 → 0 -/
theorem i3 (g : RM) (hg : InG SU2 g) : REq (fun n => ratR.add (gp g n) (gc g n)) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      (try dsimp only); unfold e4 e5 e6 e8 e9 ga gb gc gd gp gq gr gt; lib_ring⟩)
    (zadd (zadd (zadd (zmul (ce g hg 1 1 l1 l1).1 (z4 g hg)) (zneg (zmul (ce g hg 1 1 l1 l1).2 (z5 g hg))))
        (zneg (zmul (ce g hg 1 0 l1 l0).1 (z6 g hg))))
      (zneg (zadd (zmul (ce g hg 0 1 l0 l1).1 (z8 g hg)) (zmul (ce g hg 0 1 l0 l1).2 (z9 g hg)))))

/-- Im g10 − Im g01 → 0 -/
theorem i4 (g : RM) (hg : InG SU2 g) : REq (fun n => sub ratR (gq g n) (gd g n)) z0 :=
  eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      (try dsimp only); unfold e4 e5 e6 e8 e9 ga gb gc gd gp gq gr gt sub; lib_ring⟩)
    (zadd (zadd (zadd (zmul (ce g hg 1 1 l1 l1).2 (z4 g hg)) (zmul (ce g hg 1 1 l1 l1).1 (z5 g hg)))
        (zneg (zmul (ce g hg 1 0 l1 l0).2 (z6 g hg))))
      (zneg (zadd (zmul (ce g hg 0 1 l0 l1).1 (z9 g hg)) (zneg (zmul (ce g hg 0 1 l0 l1).2 (z8 g hg))))))

/-- the first row is a unit vector -/
theorem unit4 (g : RM) (hg : InG SU2 g) : REq (fun n => ratR.add (ratR.add (ratR.mul (ga g n) (ga g n)) (ratR.mul (gb g n) (gb g n)))
    (ratR.add (ratR.mul (gc g n) (gc g n)) (ratR.mul (gd g n) (gd g n)))) (fun _ => ratR.one) := by
  apply of_zsub
  exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      (try dsimp only); unfold e0 ga gb gc gd gp gq sub; lib_ring⟩)
    (zadd (zadd (zd0 g hg) (zneg (zmul (cS' (ce g hg 1 0 l1 l0).1 (ce g hg 0 1 l0 l1).1) (i3 g hg))))
      (zneg (zmul (cA (ce g hg 1 0 l1 l0).2 (ce g hg 0 1 l0 l1).2) (i4 g hg))))


/-- **T45C-b5d: a point of SU(2) is the quaternion matrix of its first row, a unit vector** -/
theorem su2_dec (g : RM) (hg : InG SU2 g) :
    rmEq 2 g (quatM (g 0 0).1 (g 0 0).2 (g 0 1).1 (g 0 1).2) ∧
    REq (fun n => ratR.add (ratR.add (ratR.mul ((g 0 0).1 n) ((g 0 0).1 n)) (ratR.mul ((g 0 0).2 n) ((g 0 0).2 n)))
      (ratR.add (ratR.mul ((g 0 1).1 n) ((g 0 1).1 n)) (ratR.mul ((g 0 1).2 n) ((g 0 1).2 n)))) (fun _ => ratR.one) := by
  refine ⟨fun i j hi hj => ?_, unit4 g hg⟩
  cases PowSU2.lt2 i hi with
  | inl hi0 =>
    subst hi0
    cases PowSU2.lt2 j hj with
    | inl hj0 => subst hj0; exact ⟨eqv_refl ratR ratPos _, eqv_refl ratR ratPos _⟩
    | inr hj1 => subst hj1; exact ⟨eqv_refl ratR ratPos _, eqv_refl ratR ratPos _⟩
  | inr hi1 =>
    subst hi1
    cases PowSU2.lt2 j hj with
    | inl hj0 =>
      subst hj0
      have a : REq (g 1 0).1 (fun n => ratR.neg ((g 0 1).1 n)) := of_zsub (eqv_trans ratR ratPos ratOF
        (eqv_ev ⟨0, fun n _ => by
          show sub ratR ((g 1 0).1 n) (ratR.neg ((g 0 1).1 n)) = ratR.add (gp g n) (gc g n)
          unfold gp gc sub; lib_ring⟩) (i3 g hg))
      have b : REq (g 1 0).2 (g 0 1).2 := of_zsub (i4 g hg)
      exact ⟨a, b⟩
    | inr hj1 =>
      subst hj1
      have a : REq (g 1 1).1 (g 0 0).1 := of_zsub (i1 g hg)
      have b : REq (g 1 1).2 (fun n => ratR.neg ((g 0 0).2 n)) := of_zsub (eqv_trans ratR ratPos ratOF
        (eqv_ev ⟨0, fun n _ => by
          show sub ratR ((g 1 1).2 n) (ratR.neg ((g 0 0).2 n)) = ratR.add (gt g n) (gb g n)
          unfold gt gb sub; lib_ring⟩) (i2 g hg))
      exact ⟨a, b⟩

end Open.YangMillsC.SU2Dec

#print axioms Open.YangMillsC.SU2Dec.pt_g
#print axioms Open.YangMillsC.SU2Dec.val
#print axioms Open.YangMillsC.SU2Dec.rabs_eq
#print axioms Open.YangMillsC.SU2Dec.ev0
#print axioms Open.YangMillsC.SU2Dec.zd0
#print axioms Open.YangMillsC.SU2Dec.ev2
#print axioms Open.YangMillsC.SU2Dec.z2
#print axioms Open.YangMillsC.SU2Dec.ev3
#print axioms Open.YangMillsC.SU2Dec.z3
#print axioms Open.YangMillsC.SU2Dec.ev4
#print axioms Open.YangMillsC.SU2Dec.z4
#print axioms Open.YangMillsC.SU2Dec.ev5
#print axioms Open.YangMillsC.SU2Dec.z5
#print axioms Open.YangMillsC.SU2Dec.ev6
#print axioms Open.YangMillsC.SU2Dec.z6
#print axioms Open.YangMillsC.SU2Dec.ev8
#print axioms Open.YangMillsC.SU2Dec.z8
#print axioms Open.YangMillsC.SU2Dec.ev9
#print axioms Open.YangMillsC.SU2Dec.z9
#print axioms Open.YangMillsC.SU2Dec.ce
#print axioms Open.YangMillsC.SU2Dec.l0
#print axioms Open.YangMillsC.SU2Dec.l1
#print axioms Open.YangMillsC.SU2Dec.i1
#print axioms Open.YangMillsC.SU2Dec.i2
#print axioms Open.YangMillsC.SU2Dec.i3
#print axioms Open.YangMillsC.SU2Dec.i4
#print axioms Open.YangMillsC.SU2Dec.unit4
#print axioms Open.YangMillsC.SU2Dec.su2_dec

/-
  ym/LowTower — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17c): shell after shell, the losses from trial functions.
    Sy        a finite weighted set with a kernel; T its trace, Dq the sum of its squares
    Red C     from S to S': T S ≤ C T S' and Dq S' ≤ Dq S
    cmp, red  **the compression to the low modes along trial functions (ym/LowTrial) is such a step** as soon as the trace is at most C times the compressed trace
    Ch xs     a chain of steps with the constants 1 + x, x in the list xs
    tower     **if the last system has loss C', the first has loss (Π (1 + x))² C'**
    uni       **with 2 Σ x ≤ 1 the loss is at most 4 C'**, whatever the number of the shells
  So for a slice it is enough to have, for each shell at given longer waves, a trial function whose excess x is summable over the shells with a bound uniform in the
  box, and the loss of the last, small system of the longest waves.  For the slice no such trial functions are given here; Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LowTrial
import ym.ModeList

namespace LowTower

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd
open ModeList (su pe Nn pe_nn pe_two)

/-- a finite weighted set with a kernel -/
structure Sy where
  A : Type
  w : A → Q
  l : List A
  V : A → A → Q
  w0 : ∀ z, ratO.le ratR.zero (w z)

def T (S : Sy) : Q := I ratR S.w S.l (fun a => S.V a a)
def Dq (S : Sy) : Q := I ratR S.w S.l (fun a => I ratR S.w S.l (fun a' => ratR.mul (S.V a a') (S.V a a')))

def Red (C : Q) (S S' : Sy) : Prop := ratO.le (T S) (ratR.mul C (T S')) ∧ ratO.le (Dq S') (Dq S)

theorem I_wv {B : Type} (w v : B → Q) (l : List B) (f : B → Q) : I ratR (fun b => ratR.mul (w b) (v b)) l f = I ratR w l (fun b => ratR.mul (v b) (f b)) := by
  refine sm_cg ratR _ _ (fun x => ?_) l
  show ratR.mul (ratR.mul (w x) (v x)) (f x) = ratR.mul (w x) (ratR.mul (v x) (f x))
  generalize w x = p
  generalize v x = q
  generalize f x = r
  lib_ring

section
variable {B Y : Type} (w : B → Q) (l : List B) (w' : Y → Q) (l' : List Y) (w0 : ∀ b, ratO.le ratR.zero (w b)) (w0' : ∀ y, ratO.le ratR.zero (w' y))
  (h : B → Y → B → Y → Q) (u : B → Y → Q) (v : B → Q) (v0 : ∀ b, ratO.le ratR.zero (v b))

/-- the system of the pairs -/
def pr : Sy := ⟨B × Y, ww ratR w w', px l' l, fun p q => h p.1 p.2 q.1 q.2, fun p => ratO.mul_nonneg _ _ (w0 p.1) (w0' p.2)⟩
/-- the compression to the low modes -/
def cmp : Sy := ⟨B, fun b => ratR.mul (w b) (v b), l, LowTrial.G w' l' h u, fun b => ratO.mul_nonneg _ _ (w0 b) (v0 b)⟩

theorem t_cmp : T (cmp w l w' l' w0 h u v v0) = LowTrial.tG w l w' l' h u v := I_wv w v l _

theorem d_cmp : Dq (cmp w l w' l' w0 h u v v0) = LowTrial.dG w l w' l' h u v := by
  refine (I_wv w v l _).trans (I_cg ratR w l _ _ (fun b => ?_))
  show ratR.mul (v b) (I ratR (fun b => ratR.mul (w b) (v b)) l (fun b' => ratR.mul (LowTrial.G w' l' h u b b') (LowTrial.G w' l' h u b b'))) = _
  rw [I_wv, ← I_c]
  refine I_cg ratR w l _ _ (fun b' => ?_)
  show ratR.mul (v b) (ratR.mul (v b') (ratR.mul (LowTrial.G w' l' h u b b') (LowTrial.G w' l' h u b b'))) = ratR.mul (ratR.mul (v b) (v b')) (ratR.mul (LowTrial.G w' l' h u b b') (LowTrial.G w' l' h u b b'))
  generalize v b = p
  generalize v b' = q
  generalize LowTrial.G w' l' h u b b' = g
  lib_ring

theorem d_pr : Dq (pr w l w' l' w0 w0' h) = LowTrial.D w l w' l' h := by
  refine (I_pr ratR w l w' l' _).trans (I_cg ratR w l _ _ (fun b => ?_))
  refine (I_cg ratR w' l' _ _ (fun y => I_pr ratR w l w' l' _)).trans ?_
  exact swp2 b
where
  swp2 (b : B) : I ratR w' l' (fun y => I ratR w l (fun b' => I ratR w' l' (fun y' => ratR.mul (h b y b' y') (h b y b' y')))) =
      I ratR w l (fun b' => I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (h b y b' y') (h b y b' y')))) :=
    FibLoss.sw ratR w' w l (fun y b' => I ratR w' l' (fun y' => ratR.mul (h b y b' y') (h b y b' y'))) l'

/-- **the compression is a step** -/
theorem red (C : Q) (hv : ∀ b, ratR.mul (v b) (LowTrial.s w' l' u b) = ratR.one)
    (ht : ratO.le (I ratR w l (fun b => I ratR w' l' (fun y => h b y b y))) (ratR.mul C (LowTrial.tG w l w' l' h u v))) :
    Red C (pr w l w' l' w0 w0' h) (cmp w l w' l' w0 h u v v0) := by
  refine ⟨?_, ?_⟩
  · rw [t_cmp]
    exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (I_pr ratR w l w' l' _)) ht
  · rw [d_cmp, d_pr]
    exact LowTrial.low w l w' l' w0 w0' h u v v0 hv
end

/-- a chain of steps with the constants 1 + x -/
def Ch : List Q → Sy → Sy → Prop
  | [], S, S' => Red ratR.one S S'
  | x :: t, S, S' => ∃ S1, Red (ratR.add ratR.one x) S S1 ∧ Ch t S1 S'

theorem ch_red : ∀ (t : List Q) (S S' : Sy), Nn t → Ch t S S' → Red (pe t) S S'
  | [], _, _, _, h => h
  | x :: t, S, S', hn, ⟨S1, h1, h2⟩ => by
    have r := ch_red t S1 S' hn.2 h2
    have x0 := nn_add ratR ratO _ _ LimLe.one_pos.1 hn.1
    refine ⟨?_, ratO.le_trans _ _ _ r.2 h1.2⟩
    show ratO.le (T S) (ratR.mul (ratR.mul (ratR.add ratR.one x) (pe t)) (T S'))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1.1) (ratO.mul_nonneg _ _ x0 (to_sub ratR ratO _ _ r.1))) ?_
    generalize pe t = p
    generalize T S = a
    generalize T S1 = b
    generalize T S' = c
    lib_ring

/-- **shell after shell** -/
theorem tower (t : List Q) (S S' : Sy) (C' : Q) (hn : Nn t) (h : Ch t S S') (t0 : ratO.le ratR.zero (T S)) (C0 : ratO.le ratR.zero C')
    (hl : ratO.le (ratR.mul (T S') (T S')) (ratR.mul C' (Dq S'))) : ratO.le (ratR.mul (T S) (T S)) (ratR.mul (ratR.mul (ratR.mul (pe t) (pe t)) C') (Dq S)) := by
  have r := ch_red t S S' hn h
  have a := TwGroup.mul2 ratR ratO _ _ _ _ t0 t0 r.1 r.1
  have pp := SphPos.sq0 (pe t)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ pp (to_sub ratR ratO _ _ hl)))
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ pp C0) (to_sub ratR ratO _ _ r.2))) ?_
  generalize pe t = p
  generalize T S = a'
  generalize T S' = c
  generalize Dq S = d
  generalize Dq S' = d'
  lib_ring

/-- **uniform in the number of the shells** -/
theorem uni (t : List Q) (S S' : Sy) (C' : Q) (hn : Nn t) (hs : ratO.le (ratR.add (su t) (su t)) ratR.one) (h : Ch t S S') (t0 : ratO.le ratR.zero (T S)) (C0 : ratO.le ratR.zero C')
    (hl : ratO.le (ratR.mul (T S') (T S')) (ratR.mul C' (Dq S'))) :
    ratO.le (ratR.mul (T S) (T S)) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) C') (Dq S)) := by
  have p2 := pe_two t hn hs
  have p0 := pe_nn t hn
  have q := TwGroup.mul2 ratR ratO _ _ _ _ p0 p0 p2 p2
  have d0 : ratO.le ratR.zero (Dq S) := I_nn ratR ratO S.w S.l S.w0 _ (fun _ => I_nn ratR ratO S.w S.l S.w0 _ (fun _ => SphPos.sq0 _))
  refine ratO.le_trans _ _ _ (tower t S S' C' hn h t0 C0 hl) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ C0 d0) (to_sub ratR ratO _ _ q)) ?_)
  generalize pe t = p
  generalize Dq S = d
  lib_ring

end LowTower
#print axioms LowTower.I_wv
#print axioms LowTower.t_cmp
#print axioms LowTower.d_cmp
#print axioms LowTower.d_pr
#print axioms LowTower.red
#print axioms LowTower.ch_red
#print axioms LowTower.tower
#print axioms LowTower.uni

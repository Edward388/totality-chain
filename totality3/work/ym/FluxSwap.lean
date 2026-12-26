/-
  ym/FluxSwap — T45, CL1-b3, step 4b, route 3, step 3-5b1: the exchange of the two flux planes (1, 2) and (0, 3).
    wA         the exchange of the directions 0, 1 and of 2, 3;  wB the exchange of 0, 2 and of 1, 3
    swA_*, swB_*   the partition functions without flux, with one flux and with both fluxes in the exchanged box: the planes (1, 2) and (0, 3) change places
    pn_*       the four partition functions as An, Cn of ym/BoxDbl with the direction 3 as time
  With these any of the four sides can be taken as the time.  Lean 4 core only, no axioms.
-/
import ym.BoxDbl

namespace FluxSwap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LatKer BoxKer StepAct TrBox TrFlux GSeq BoxDbl GBox
open TwistBox (St pls sg co)
open RadMom (ab)
open SliceKer SliceFlux SliceTwist TrunProd LimLe BoxIter SliceIter

/-- the partition function of the box s with the fluxes F -/
def PF (s : St) (F : List (Nat × Nat)) (β : Q) : LimLe.Sq := zn s (sg F) β

theorem zn_ext (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (β : Q) (m : Nat) : zn s σ β m = zn s τ β m :=
  congrArg (ratR.mul (ExpRat.cfQ (od m))) (zg_ext s σ τ h β (od m))

/-! ## the two exchanges -/

def wA (s : St) : St := (s.2.1, s.1, s.2.2.2, s.2.2.1)

def wB (s : St) : St := (s.2.2.1, s.2.2.2, s.1, s.2.1)

theorem zA (s : St) (τ : St → Nat × Nat → Q) (β : Q) (m : Nat) : zn s (g01 (g23 τ)) β m = zn (wA s) τ β m := (zn01 s _ β m).trans (zn23 _ τ β m)

theorem zB (s : St) (τ : St → Nat × Nat → Q) (β : Q) (m : Nat) : zn s (g12 (g01 (g23 (g12 τ)))) β m = zn (wB s) τ β m :=
  (zn12 s _ β m).trans ((zn01 _ _ β m).trans ((zn23 _ _ β m).trans (zn12 _ τ β m)))

theorem cnd (a b : Bool) (x y : Q) : cond (true && (a && b)) x y = cond (true && (b && a)) x y := by
  cases a <;> cases b <;> rfl

variable (s : St) (β : Q) (m : Nat)

theorem swA_0 : PF s [] β m = PF (wA s) [] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [] z p = g01 (g23 (sg [])) z p) rfl rfl rfl rfl rfl rfl) β m).trans (zA s _ β m)

theorem swA_p : PF s [(1, 2)] β m = PF (wA s) [(0, 3)] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [(1, 2)] z p = g01 (g23 (sg [(0, 3)])) z p) rfl rfl rfl rfl rfl rfl) β m).trans (zA s _ β m)

theorem swA_q : PF s [(0, 3)] β m = PF (wA s) [(1, 2)] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [(0, 3)] z p = g01 (g23 (sg [(1, 2)])) z p) rfl rfl rfl rfl rfl rfl) β m).trans (zA s _ β m)

theorem swA_2 : PF s [(1, 2), (0, 3)] β m = PF (wA s) [(1, 2), (0, 3)] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [(1, 2), (0, 3)] z p = g01 (g23 (sg [(1, 2), (0, 3)])) z p) rfl rfl rfl rfl rfl rfl) β m).trans (zA s _ β m)

theorem swB_0 : PF s [] β m = PF (wB s) [] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [] z p = g12 (g01 (g23 (g12 (sg [])))) z p) rfl rfl rfl rfl rfl rfl) β m).trans (zB s _ β m)

theorem swB_p : PF s [(1, 2)] β m = PF (wB s) [(0, 3)] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [(1, 2)] z p = g12 (g01 (g23 (g12 (sg [(0, 3)])))) z p) rfl rfl rfl (cnd (Nat.beq z.2.1 0) (Nat.beq z.2.2.1 0) _ _) rfl rfl) β m).trans (zB s _ β m)

theorem swB_q : PF s [(0, 3)] β m = PF (wB s) [(1, 2)] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [(0, 3)] z p = g12 (g01 (g23 (g12 (sg [(1, 2)])))) z p) rfl rfl (cnd (Nat.beq z.1 0) (Nat.beq z.2.2.2 0) _ _) rfl rfl rfl) β m).trans (zB s _ β m)

theorem swB_2 : PF s [(1, 2), (0, 3)] β m = PF (wB s) [(1, 2), (0, 3)] β m :=
  (zn_ext s _ _ (fun z _ => all6 (fun p => sg [(1, 2), (0, 3)] z p = g12 (g01 (g23 (g12 (sg [(1, 2), (0, 3)])))) z p) rfl rfl (cnd (Nat.beq z.1 0) (Nat.beq z.2.2.2 0) _ _)
    (cnd (Nat.beq z.2.1 0) (Nat.beq z.2.2.1 0) _ _) rfl rfl) β m).trans (zB s _ β m)

/-! ## the four partition functions with the direction 3 as time -/

/-- no signs inside the slice -/
def s0 : Tr → Nat × Nat → Q := fun _ _ => ratR.one

theorem s0_ab (z : Tr) (p : Nat × Nat) : ab ratR ratO (s0 z p) ratR.one := TrunProd.ab_self _ one_nn

section
variable (L : Tr) (n : Nat) (g : Q)

theorem pn_0 : An L g s0 n m = PF (bx L n) [] (b2 g) m :=
  zn_ext _ _ _ (fun z _ => all6 (fun p => sg4 L s0 (fun _ => no) z p = sg [] z p) rfl rfl rfl rfl rfl rfl) _ m

theorem pn_p : An L g s12 n m = PF (bx L n) [(1, 2)] (b2 g) m := zn_ext _ _ _ (sg_one L n) _ m

theorem pn_q : Cn L g s0 n m = PF (bx L n) [(0, 3)] (b2 g) m :=
  zn_ext _ _ _ (fun z hz => all6 (fun p => sg4 L s0 (e0 L) z p = sg [(0, 3)] z p) rfl rfl (sg_two L n z hz (0, 3) (.tail _ (.tail _ (.head _)))) rfl
    (sg_two L n z hz (1, 3) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (sg_two L n z hz (2, 3) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) _ m

theorem pn_2 : Cn L g s12 n m = PF (bx L n) [(1, 2), (0, 3)] (b2 g) m := zn_ext _ _ _ (sg_two L n) _ m

end

end FluxSwap

#print axioms FluxSwap.swA_p
#print axioms FluxSwap.swA_2
#print axioms FluxSwap.swB_p
#print axioms FluxSwap.swB_q
#print axioms FluxSwap.swB_2
#print axioms FluxSwap.pn_0
#print axioms FluxSwap.pn_p
#print axioms FluxSwap.pn_q
#print axioms FluxSwap.pn_2

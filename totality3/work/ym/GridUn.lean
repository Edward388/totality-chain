/-
  ym/GridUn — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 30): the Haar sum over n links and the sum over a
  grid in the coordinates, for a kernel.
    Dn t       two configurations which differ in one link, with t ≤ S for the two values
    Al η       all links are in the small set
    cd_mo      a function between 0 and 1 which is at most ε outside Al and changes by at most ε₂ under Dn t satisfies ym/GridAll.Cd
    ns_mo      **ym/UnNa.Ns for a kernel between 0 and 1 and a cut-off g between 0 and 1, both changing by at most ε₂ under Dn t, g ≤ ε outside Al**
  With ym/UnNa.un_na and ym/GridAll.en_sm this gives ym/MeasLoss.Un for the cut kernel, with a factor (κ (1 + δ)/(1 − δ))^…; the weight of the
  cut-off part (ym/SmallCo) and the factor κ are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridAll
import ym.PowMod

namespace GridUn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open CellLoss (pow)
open CubeMono (I)
open LargeCut (ws)
open SliceGp (Un Cf)
open GridCon GridIv
open StepCost (S)
open LinkInv (wn ln)
open NaProd (Na)
open GridAll (Cd)
open PowMod

def Dn (t : Q) : (n : Nat) → Cf ratR n → Cf ratR n → Prop
  | 0 => fun _ _ => False
  | n + 1 => fun x y => (x.2 = y.2 ∧ ratO.le t (S ratR x.1.1 y.1.1)) ∨ (x.1 = y.1 ∧ Dn t n x.2 y.2)

def Al (η : Q) : (n : Nat) → Cf ratR n → Prop
  | 0 => fun _ => True
  | n + 1 => fun x => Sm η x.1.1 ∧ Al η n x.2

theorem cd_mo (η t ε ε2 : Q) : ∀ n (F : Cf ratR n → Q), (∀ x, Al η n x ∨ ratO.le (F x) ε) → Mo (Dn t n) ε2 F → Cd η t ratR.one ε ε2 n F
  | 0, _, _, _ => trivial
  | n + 1, F, a, m => ⟨fun y => ⟨fun x => (a (x, y)).elim (fun h => Or.inl h.1) Or.inr, fun x x' h => by
      have k := m (x, y) (x', y) (Or.inl ⟨rfl, h⟩)
      rw [ratR.one_mul]
      exact k⟩,
    fun x => cd_mo η t ε ε2 n (fun y => F (x, y)) (fun y => (a (x, y)).elim (fun h => Or.inl h.2) Or.inr) (fun y y' h => m (x, y) (x, y') (Or.inr ⟨rfl, h⟩))⟩

section
variable {B : Type} (n : Nat) (w : Cf ratR n → Q) (l : List (Cf ratR n)) (w' : B → Q) (l' : List B) (φ : B → Cf ratR n) (w0 : ∀ z, ratO.le ratR.zero (w z))
  (w1 : I ratR w l (fun _ => ratR.one) = ratR.one) (V : Cf ratR n → Cf ratR n → Q) (V1 : ∀ x y, ratO.le ratR.zero (V x y) ∧ ratO.le (V x y) ratR.one)
  (g : Cf ratR n → Q) (g1 : U1 g) (η t ε ε2 σ e : Q) (e0 : ratO.le ratR.zero ε2) (gs : ∀ x, Al η n x ∨ ratO.le (g x) ε)
  (gm : Mo (Dn t n) ε2 g) (Va : ∀ y, Mo (Dn t n) ε2 (fun x => V x y)) (Vb : ∀ x, Mo (Dn t n) ε2 (V x))
  (H : ∀ G : Cf ratR n → Q, (∀ x, ratO.le ratR.zero (G x)) → (∀ x, ratO.le (G x) ratR.one) → Cd η t ratR.one ε (ratR.add ε2 (ratR.add ε2 ε2)) n G → Na w l w' l' φ σ e G)

include w0 w1 g1 in
theorem ws_1 : ratO.le (I ratR (ws ratR w g) l (fun _ => ratR.one)) ratR.one := by
  rw [UnNa.I_ws]
  exact ratO.le_trans _ _ _ (CubeMono.I_mo ratR ratO w l w0 _ (fun _ => ratR.one) (fun x => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring : ratR.mul (g x) ratR.one = g x)) (g1 x).2)) (R2aAbs.leq ratR ratO _ _ w1)

include g1 gs H in
theorem one_f (f : Cf ratR n → Q) (f1 : U1 f) (m : Mo (Dn t n) (ratR.add ε2 (ratR.add ε2 ε2)) (fun x => ratR.mul (g x) (f x))) : Na w l w' l' φ σ e (fun x => ratR.mul (g x) (f x)) := by
  have u := u1_mu g f g1 f1
  refine H _ (fun x => (u x).1) (fun x => (u x).2) (cd_mo η t ε _ n _ (fun x => (gs x).elim Or.inl (fun h => Or.inr ?_)) m)
  refine ratO.le_trans _ _ _ (MeasLoss.ml _ _ _ (g1 x).1 (f1 x).2) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring : ratR.mul (g x) ratR.one = g x)) h)

include w0 w1 V1 g1 e0 gs gm Va Vb H in
/-- **the four families** -/
theorem ns_mo (m : Nat) : UnNa.Ns w l V g w' l' φ σ e m := by
  have W0 : ∀ z, ratO.le ratR.zero (ws ratR w g z) := fun z => ratO.mul_nonneg _ _ (g1 z).1 (w0 z)
  have W1 := ws_1 n w l w0 w1 g g1
  have o := one_f n w l w' l' φ g g1 η t ε ε2 σ e gs H
  have p1 := pow_1 (ws ratR w g) l W0 W1 V V1
  exact ⟨fun k p q _ => o _ (u1_mu _ _ (V1 p) (fun z => p1 k z q)) (f_st (Dn t n) _ l W0 W1 V V1 ε2 e0 Va Vb g g1 gm k p q),
    o _ (fun p => p1 m p p) (f_di (Dn t n) _ l W0 W1 V V1 ε2 e0 Va Vb g g1 gm m),
    fun p => o _ (u1_mu _ _ (p1 m p) (p1 m p)) (f_sq (Dn t n) _ l W0 W1 V V1 ε2 e0 Vb g g1 gm m p),
    o _ (so_1 _ l W0 W1 V V1 m) (f_so (Dn t n) _ l W0 W1 V V1 ε2 e0 Va g g1 gm m)⟩
end

end GridUn
#print axioms GridUn.cd_mo
#print axioms GridUn.ws_1
#print axioms GridUn.one_f
#print axioms GridUn.ns_mo

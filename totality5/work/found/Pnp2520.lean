/-
  T330 piece 2520. found/Pnp2520 -- W37 tool (cc), step 20: Sigma_3-SAT is no function of few MOD_6 gates with
  arbitrary accepting sets.
  Walls: wall W53 (generalized gates; literature model, original checked: Pago arXiv 2604.04760v2, IKK arXiv
  2106.02947) for the bottom level; the top is any Boolean function.
  A generalized gate (g, A) of Pnp2518 projects through the AND template like a restricted one (the constants move
  into the shift, the rule A stays): gvA_prj. So a decider of Sig3Lang on the template length that is any function F
  of generalized gates G gives AND_m as F of the projected gates (and_juntaA), and by Pnp2518.junta6A
  3^m <= 2^m prod_g (13 + 18 |L_g|) (sig3_juntaA); with t gates of fan-in at most d, 3^m <= 2^m (13 + 18 d)^t
  (sig3_juntaA_t).
    * prjA, gvA_prj, gvsA_prj, prdA_prj, and_juntaA, sig3_juntaA, FanA, prdA_le, sig3_juntaA_t.
  CIC dependence: none.
-/
import found.Pnp2502
import found.Pnp2518
import found.Pnp2515
import lib.Semi
namespace Found.Pnp2520
set_option autoImplicit false
open Found.Pnp2493 (andB)
open Found.Pnp2496 (BG par m3)
open Found.Pnp2518 (BGA gvA gvsA prdA junta6A)
open Found.Pnp2500 (prjB len_prjL and_list cnt_prj)
open Found.Pnp2478 (tv)
open LibAccEwAF2 (asgB)
open LibAccBinCnf (fill)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF)

def prjA (τ : Nat -> Sum Bool Nat) (g : BGA) : BGA := (prjB τ g.1, g.2)

theorem gvA_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) (g : BGA) :
    gvA (prjA τ g) x = gvA g y := by
  show g.2 (par (Found.Pnp2496.cnt (prjB τ g.1) x)) (m3 (Found.Pnp2496.cnt (prjB τ g.1) x)) =
    g.2 (par (Found.Pnp2496.cnt g.1 y)) (m3 (Found.Pnp2496.cnt g.1 y))
  rw [cnt_prj τ x y hy]

theorem gvsA_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) :
    forall G : List BGA, gvsA (G.map (prjA τ)) x = gvsA G y
  | [] => rfl
  | g :: G => by
    show gvA (prjA τ g) x :: gvsA (G.map (prjA τ)) x = gvA g y :: gvsA G y
    rw [gvA_prj τ x y hy, gvsA_prj τ x y hy G]

theorem prdA_prj (τ : Nat -> Sum Bool Nat) : forall G : List BGA, prdA (G.map (prjA τ)) <= prdA G
  | [] => Nat.le_refl 1
  | g :: G => Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 18 (len_prjL τ g.1.1)) 13) (prdA_prj τ G)

theorem and_juntaA (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List BGA) (F : List Bool -> Bool)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> F (gvsA G y) = L y)
    (x : List Bool) (hx : x.length = m) :
    F (gvsA (G.map (prjA (LibAccSatLb.getT (Found.Pnp2499.tA m W)))) x) = andB x := by
  rw [gvsA_prj _ x (fill (asgB x) (Found.Pnp2499.tA m W)) (fun i => Found.Pnp2480.tv_fill _ _ i),
    hd (fill (asgB x) (Found.Pnp2499.tA m W)) (LibAccNechCount.len_map _ _), Found.Pnp2499.fill_tA]
  have sp := Found.Pnp2499.sig3_and (asgB x) m W hW
  have ha : Found.Pnp2499.andN (asgB x) 0 m = andB x := by rw [← hx]; exact and_list x
  rw [ha] at sp
  cases e : andB x with
  | true => exact (hL _).2 (sp.2 e)
  | false =>
    cases hl : L (encSig3 W (shiftF (Found.Pnp2464.fC (asgB x) (Found.Pnp2499.aT m)))) with
    | false => rfl
    | true =>
      have q := sp.1 ((hL _).1 hl)
      rw [e] at q
      exact Bool.noConfusion q

/-- **A decider of Sig3Lang that is any function of generalized MOD_6 gates has 3^m <= 2^m prod_g (13 + 18 |L_g|).** -/
theorem sig3_juntaA (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List BGA) (F : List Bool -> Bool)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> F (gvsA G y) = L y) :
    3 ^ m <= 2 ^ m * prdA G :=
  Nat.le_trans (junta6A m _ F (and_juntaA L hL m W hW G F hd)) (Nat.mul_le_mul_left _ (prdA_prj _ G))

/-- Every gate has fan-in at most d. -/
def FanA (d : Nat) : List BGA -> Prop
  | [] => True
  | g :: G => g.1.1.length <= d /\ FanA d G

theorem prdA_le (d : Nat) : forall G : List BGA, FanA d G -> prdA G <= (13 + 18 * d) ^ G.length
  | [], _ => Nat.le_refl 1
  | g :: G, h => by
    show (13 + 18 * g.1.1.length) * prdA G <= (13 + 18 * d) ^ G.length * (13 + 18 * d)
    rw [Nat.mul_comm _ (13 + 18 * d)]
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 18 h.1) 13) (prdA_le d G h.2)

/-- **With t generalized gates of fan-in at most d: 3^m <= 2^m (13 + 18 d)^t.** -/
theorem sig3_juntaA_t (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W d : Nat) (hW : 4 <= 2 ^ W) (G : List BGA) (hG : FanA d G) (F : List Bool -> Bool)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> F (gvsA G y) = L y) :
    3 ^ m <= 2 ^ m * (13 + 18 * d) ^ G.length :=
  Nat.le_trans (sig3_juntaA L hL m W hW G F hd) (Nat.mul_le_mul_left _ (prdA_le d G hG))

end Found.Pnp2520

#print axioms Found.Pnp2520.gvA_prj
#print axioms Found.Pnp2520.gvsA_prj
#print axioms Found.Pnp2520.prdA_prj
#print axioms Found.Pnp2520.and_juntaA
#print axioms Found.Pnp2520.sig3_juntaA
#print axioms Found.Pnp2520.prdA_le
#print axioms Found.Pnp2520.sig3_juntaA_t

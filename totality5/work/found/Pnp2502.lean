/-
  T330 piece 2502. found/Pnp2502 -- W37 tool (cc), step 11: Sigma_3-SAT is no function of few MOD_6 gates.
  Walls avoided: W51 (the top is any Boolean function; no middle product), W47, W48, W49.
  If a decider of Sig3Lang on the input length of the AND template (Pnp2499) is an arbitrary function F of bottom
  MOD_6 gates G over literals, then projecting the gates through the template (Pnp2500.prjB, gv_prj) gives AND_m as
  F of the projected gates (and_junta), whose fan-ins are no larger (prd_prj); by Pnp2501.junta6,
  3^m <= 2^m prod_g (11 + 18 |L_g|) (sig3_junta).
    * gvs_prj, prd_prj, and_junta, sig3_junta.
  CIC dependence: none.
-/
import found.Pnp2500
import found.Pnp2501
import lib.Semi
namespace Found.Pnp2502
set_option autoImplicit false
open Found.Pnp2493 (andB)
open Found.Pnp2496 (BG gv)
open Found.Pnp2501 (gvs prd junta6)
open Found.Pnp2500 (prjB prjL gv_prj len_prjL and_list)
open Found.Pnp2478 (tv)
open LibAccEwAF2 (asgB)
open LibAccBinCnf (fill)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF)

theorem gvs_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) :
    forall G : List BG, gvs (G.map (prjB τ)) x = gvs G y
  | [] => rfl
  | g :: G => by
    show gv (prjB τ g) x :: gvs (G.map (prjB τ)) x = gv g y :: gvs G y
    rw [gv_prj τ x y hy, gvs_prj τ x y hy G]

theorem prd_prj (τ : Nat -> Sum Bool Nat) : forall G : List BG, prd (G.map (prjB τ)) <= prd G
  | [] => Nat.le_refl 1
  | g :: G => Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 18 (len_prjL τ g.1)) 11) (prd_prj τ G)

theorem and_junta (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List BG) (F : List Bool -> Bool)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> F (gvs G y) = L y)
    (x : List Bool) (hx : x.length = m) :
    F (gvs (G.map (prjB (LibAccSatLb.getT (Found.Pnp2499.tA m W)))) x) = andB x := by
  rw [gvs_prj _ x (fill (asgB x) (Found.Pnp2499.tA m W)) (fun i => Found.Pnp2480.tv_fill _ _ i),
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

/-- **A decider of Sig3Lang that is any function of MOD_6 gates has 3^m <= 2^m prod_g (11 + 18 |L_g|).** -/
theorem sig3_junta (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List BG) (F : List Bool -> Bool)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> F (gvs G y) = L y) :
    3 ^ m <= 2 ^ m * prd G :=
  Nat.le_trans (junta6 m _ F (and_junta L hL m W hW G F hd)) (Nat.mul_le_mul_left _ (prd_prj _ G))

end Found.Pnp2502

#print axioms Found.Pnp2502.gvs_prj
#print axioms Found.Pnp2502.prd_prj
#print axioms Found.Pnp2502.and_junta
#print axioms Found.Pnp2502.sig3_junta

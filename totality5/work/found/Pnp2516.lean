/-
  T330 piece 2516. found/Pnp2516 -- W37 tool (cc), step 18: Sigma_3-SAT against depth-3 MOD_6 o ANY o MOD_6 formulas
  in terms of size and fan-ins.
  Walls: W51 closed (Pnp2511, Pnp2513); the open case is W52 (middle fan-in t >= m / log m).
  Projections keep the shape: the number of bottom gates per middle gate is unchanged and bottom fan-ins do not grow
  (shapeG_prj, shapeM_prj). So a depth-3 decider of Sig3Lang on the AND template of Pnp2499 with s middle gates, middle
  fan-in t and bottom fan-in d has 3^m <= 2^m (1 + s (11 + 18 d)^t) or 2^m <= (1 + s (5 + 6 (1 + 2d)^2)^t)^2
  (sig3_shape).
    * shapeG_prj, len_map', shapeM_prj, len_mapM, sig3_shape.
  CIC dependence: none.
-/
import found.Pnp2513
import found.Pnp2515
namespace Found.Pnp2516
set_option autoImplicit false
open Found.Pnp2496 (BG)
open Found.Pnp2508 (Mid)
open Found.Pnp2511 (top63)
open Found.Pnp2513 (prjM and_sig3_3 vms_prj)
open Found.Pnp2515 (ShapeG ShapeM prdM_le prdM3_le)
open Found.Pnp2500 (prjB len_prjL)
open LibAccSig3Bin (Sig3Lang)

theorem shapeG_prj (d : Nat) (τ : Nat -> Sum Bool Nat) : forall G : List BG, ShapeG d G -> ShapeG d (G.map (prjB τ))
  | [], _ => True.intro
  | g :: G, h => ⟨Nat.le_trans (len_prjL τ g.1) h.1, shapeG_prj d τ G h.2⟩

theorem len_map' (τ : Nat -> Sum Bool Nat) : forall G : List BG, (G.map (prjB τ)).length = G.length
  | [] => rfl
  | _ :: G => congrArg Nat.succ (len_map' τ G)

theorem shapeM_prj (t d : Nat) (τ : Nat -> Sum Bool Nat) : forall M : List Mid, ShapeM t d M ->
    ShapeM t d (M.map (prjM τ))
  | [], _ => True.intro
  | m :: M, h => ⟨⟨by show (m.2.map (prjB τ)).length <= t; rw [len_map']; exact h.1.1,
      shapeG_prj d τ m.2 h.1.2⟩, shapeM_prj t d τ M h.2⟩

theorem len_mapM (τ : Nat -> Sum Bool Nat) : forall M : List Mid, (M.map (prjM τ)).length = M.length
  | [] => rfl
  | _ :: M => congrArg Nat.succ (len_mapM τ M)

/-- **Sigma_3-SAT against depth-3 MOD_6 o ANY o MOD_6: s middle gates, middle fan-in t, bottom fan-in d.** -/
theorem sig3_shape (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W t d : Nat) (hW : 4 <= 2 ^ W) (M : List Mid) (k0 : Nat) (hs : ShapeM t d M)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> top63 M k0 y = L y) :
    3 ^ m <= 2 ^ m * (1 + M.length * (11 + 18 * d) ^ t) \/
    2 ^ m <= (1 + M.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t) *
      (1 + M.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t) := by
  have hτ : forall i, Found.Pnp2480.SR m (LibAccSatLb.getT (Found.Pnp2499.tA m W) i) :=
    fun i => Found.Pnp2480.sr_get m _ i (Found.Pnp2500.sr_tA m W)
  have hs' := shapeM_prj t d (LibAccSatLb.getT (Found.Pnp2499.tA m W)) M hs
  have r := Found.Pnp2515.dep3_shape m t d _ k0 (vms_prj m _ hτ M) hs' (and_sig3_3 L hL m W hW M k0 hd)
  rw [len_mapM] at r
  exact r

end Found.Pnp2516

#print axioms Found.Pnp2516.shapeG_prj
#print axioms Found.Pnp2516.len_map'
#print axioms Found.Pnp2516.shapeM_prj
#print axioms Found.Pnp2516.len_mapM
#print axioms Found.Pnp2516.sig3_shape

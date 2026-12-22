/-
  T330 piece 2513. found/Pnp2513 -- W37 tool (cc), step 16: Sigma_3-SAT against depth-3 MOD_6 o ANY o MOD_6 formulas.
  Walls avoided: W51 (closed by Pnp2511), W47.
  Depth-3 formulas with middle gates that are functions of their own bottom MOD_6 gates are closed under projections:
  a projection acts on the bottom gates (Pnp2500.prjB) and leaves each middle function unchanged (prjM, mv_prj,
  top63_prj); bottom fan-ins do not grow (prdM_prj, prdM3_prj) and the projected formula reads only inputs below m
  (vms_prj). Through the AND template of Pnp2499, a depth-3 decider of Sig3Lang computes AND_m (and_sig3_3), so by
  Pnp2511.dep3_mod6: 3^m <= 2^m (1 + prdM M) or 2^m <= (1 + prdM3 M)^2 (sig3_dep3).
    * prjM, mv_prj, cntM_prj, top63_prj, vgs_prj, vms_prj, prdM_prj, prd3_prj, prdM3_prj, and_sig3_3, sig3_dep3.
  CIC dependence: none.
-/
import found.Pnp2511
import found.Pnp2502
namespace Found.Pnp2513
set_option autoImplicit false
open Found.Pnp2493 (andB)
open Found.Pnp2496 (BG)
open Found.Pnp2501 (gvs prd)
open Found.Pnp2503 (prd3 VGs)
open Found.Pnp2508 (Mid mv prdM)
open Found.Pnp2510 (prdM3 VMs)
open Found.Pnp2511 (cntM top63 dep3_mod6)
open Found.Pnp2500 (prjB prjL len_prjL vl_prj and_list)
open Found.Pnp2502 (gvs_prj prd_prj)
open Found.Pnp2478 (tv)
open Found.Pnp2480 (SR)
open LibAccEwAF2 (asgB)
open LibAccBinCnf (fill)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF)

def prjM (τ : Nat -> Sum Bool Nat) (m : Mid) : Mid := (m.1, m.2.map (prjB τ))

theorem mv_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) (m : Mid) :
    mv (prjM τ m) x = mv m y := by
  show m.1 (gvs (m.2.map (prjB τ)) x) = m.1 (gvs m.2 y)
  rw [gvs_prj τ x y hy]

theorem cntM_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) :
    forall M : List Mid, cntM x (M.map (prjM τ)) = cntM y M
  | [] => rfl
  | m :: M => by
    show cond (mv (prjM τ m) x) 1 0 + cntM x (M.map (prjM τ)) = cond (mv m y) 1 0 + cntM y M
    rw [mv_prj τ x y hy, cntM_prj τ x y hy M]

theorem top63_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i))
    (M : List Mid) (k0 : Nat) : top63 (M.map (prjM τ)) k0 x = top63 M k0 y := by
  show (Found.Pnp2496.par (k0 + cntM x (M.map (prjM τ))) || Found.Pnp2493.nzB (Found.Pnp2496.m3 (k0 + cntM x (M.map (prjM τ))))) =
    (Found.Pnp2496.par (k0 + cntM y M) || Found.Pnp2493.nzB (Found.Pnp2496.m3 (k0 + cntM y M)))
  rw [cntM_prj τ x y hy]

theorem vgs_prj (m : Nat) (τ : Nat -> Sum Bool Nat) (hτ : forall i, SR m (τ i)) :
    forall G : List BG, VGs m (G.map (prjB τ))
  | [] => True.intro
  | g :: G => ⟨vl_prj m τ hτ g.1, vgs_prj m τ hτ G⟩

theorem vms_prj (m : Nat) (τ : Nat -> Sum Bool Nat) (hτ : forall i, SR m (τ i)) :
    forall M : List Mid, VMs m (M.map (prjM τ))
  | [] => True.intro
  | c :: M => ⟨vgs_prj m τ hτ c.2, vms_prj m τ hτ M⟩

theorem prdM_prj (τ : Nat -> Sum Bool Nat) : forall M : List Mid, prdM (M.map (prjM τ)) <= prdM M
  | [] => Nat.le_refl 0
  | m :: M => Nat.add_le_add (prd_prj τ m.2) (prdM_prj τ M)

theorem prd3_prj (τ : Nat -> Sum Bool Nat) : forall G : List BG, prd3 (G.map (prjB τ)) <= prd3 G
  | [] => Nat.le_refl 1
  | g :: G => by
    have h1 : 1 + 2 * (prjL τ g.1).1.length <= 1 + 2 * g.1.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (len_prjL τ g.1)) 1
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 h1)) 5) (prd3_prj τ G)

theorem prdM3_prj (τ : Nat -> Sum Bool Nat) : forall M : List Mid, prdM3 (M.map (prjM τ)) <= prdM3 M
  | [] => Nat.le_refl 0
  | m :: M => Nat.add_le_add (prd3_prj τ m.2) (prdM3_prj τ M)

theorem and_sig3_3 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (M : List Mid) (k0 : Nat)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> top63 M k0 y = L y)
    (x : List Bool) (hx : x.length = m) :
    top63 (M.map (prjM (LibAccSatLb.getT (Found.Pnp2499.tA m W)))) k0 x = andB x := by
  rw [top63_prj _ x (fill (asgB x) (Found.Pnp2499.tA m W)) (fun i => Found.Pnp2480.tv_fill _ _ i),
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

/-- **Sigma_3-SAT against depth-3 MOD_6 o ANY o MOD_6 formulas.** -/
theorem sig3_dep3 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (M : List Mid) (k0 : Nat)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> top63 M k0 y = L y) :
    3 ^ m <= 2 ^ m * (1 + prdM M) \/ 2 ^ m <= (1 + prdM3 M) * (1 + prdM3 M) := by
  have hτ : forall i, SR m (LibAccSatLb.getT (Found.Pnp2499.tA m W) i) :=
    fun i => Found.Pnp2480.sr_get m _ i (Found.Pnp2500.sr_tA m W)
  cases dep3_mod6 m _ k0 (vms_prj m _ hτ M) (and_sig3_3 L hL m W hW M k0 hd) with
  | inl h => exact Or.inl (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left (prdM_prj _ M) 1)))
  | inr h =>
    have w := Nat.add_le_add_left (prdM3_prj (LibAccSatLb.getT (Found.Pnp2499.tA m W)) M) 1
    exact Or.inr (Nat.le_trans h (Nat.mul_le_mul w w))

end Found.Pnp2513

#print axioms Found.Pnp2513.mv_prj
#print axioms Found.Pnp2513.cntM_prj
#print axioms Found.Pnp2513.top63_prj
#print axioms Found.Pnp2513.vgs_prj
#print axioms Found.Pnp2513.vms_prj
#print axioms Found.Pnp2513.prdM_prj
#print axioms Found.Pnp2513.prd3_prj
#print axioms Found.Pnp2513.prdM3_prj
#print axioms Found.Pnp2513.and_sig3_3
#print axioms Found.Pnp2513.sig3_dep3

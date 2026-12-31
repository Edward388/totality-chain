/-
  T330 piece 3508. found/Pnp3508 -- chain 3, step c5d-13d: value bounds for sqNatT, aNT and depth2T.
  sqNatT m j squares j times from m (st_sq), aNT j n applies a -> 3a^2 + 2a^3 j times from n (st_aN). Every value met in
  one step is at most the next state, so both stay below W when every state up to j is at most M (vb_sqNatT, vb_aNT).
  depth2T N is depthT twice on 2N, bounded by vb_depthT (Pnp3486) twice (vb_depth2T).
    * st_sq, vb_sqNatT, aN_step, st_aN, vb_aNT, vb_depth2T (with Pnp130.le_two_mul, Pnp196.le_three).
  CIC dependence: none.
-/
import found.Pnp3507
import found.Pnp3486
import found.Pnp3405
import found.Pnp3308
import found.Pnp130
import found.Pnp196
namespace Found.Pnp3508
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (nrec_congr)
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT depthT den_depthT)
open Found.Pnp3308 (sqNatT sq_nrec den_sqNatT aNT aN_nrec den_aNT depth2T)

variable {G : List Ty}


theorem st_sq (m : Tm G .nat) (r : Env G) (i : Nat) :
    nrec (den (G := G) m r) (fun i acc => den (G := Ty.nat :: Ty.nat :: G) (mulT (.var .z) (.var .z))
      (.cons (t := .nat) acc (.cons (t := .nat) i r))) i = LibAccEvalI.sqNat (den m r) i :=
  (nrec_congr (den m r) _ (fun _ a => Nat.mul a a) (fun _ _ => den_mulT _ _ _) i).trans (sq_nrec (den m r) i)

/-- **repeated squaring.** -/
theorem vb_sqNatT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (m j : Tm G .nat) (r : Env G) (hm : VB V m r)
    (hj : VB V j r) (hs : forall i, Nat.le i (den j r) -> Nat.le (LibAccEvalI.sqNat (den m r) i) M) :
    VB V (sqNatT m j) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  refine ⟨?_, hj, hm, fun i hi => ?_⟩
  · exact Eq.mpr (congrArg (fun x : Nat => (cV (vcN x)).length <= V) (den_sqNatT m j r))
      (Found.Pnp3002.nb M V hM _ (hs _ (Nat.le_refl _)))
  · rw [st_sq m r i]
    have ha : Nat.le (LibAccEvalI.sqNat (den m r) i) M := hs i (Nat.le_of_lt hi)
    exact Found.Pnp3163.vb_mulT M V h3 (.var .z) (.var .z) _ (Found.Pnp3002.nb M V hM _ ha) (Found.Pnp3002.nb M V hM _ ha)
      ha (hs (i + 1) hi)

theorem aN_step (r : Env G) (i a : Nat) :
    den (addT (mulT (numT 3) (mulT (.var .z) (.var .z))) (mulT (numT 2) (mulT (mulT (.var .z) (.var .z)) (.var .z))))
      (Env.cons (t := .nat) a (Env.cons (t := .nat) i r)) =
      Nat.add (Nat.mul 3 (Nat.mul a a)) (Nat.mul 2 (Nat.mul (Nat.mul a a) a)) := by
  rw [den_add, den_mulT, den_mulT, den_numT, den_mulT, den_mulT, den_numT, den_mulT]
  rfl

theorem st_aN (n : Tm G .nat) (r : Env G) (i : Nat) :
    nrec (den (G := G) n r) (fun i acc => den (G := Ty.nat :: Ty.nat :: G)
      (addT (mulT (numT 3) (mulT (.var .z) (.var .z))) (mulT (numT 2) (mulT (mulT (.var .z) (.var .z)) (.var .z))))
      (.cons (t := .nat) acc (.cons (t := .nat) i r))) i = LibAccFoldI.aN i (den n r) :=
  (nrec_congr (den n r) _ _ (aN_step r) i).trans (aN_nrec (den n r) i)

/-- **the fold bound aN.** -/
theorem vb_aNT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h3M : 3 <= M) (j n : Tm G .nat) (r : Env G)
    (hj : VB V j r) (hn : VB V n r) (ha : forall i, Nat.le i (den j r) -> Nat.le (LibAccFoldI.aN i (den n r)) M) :
    VB V (aNT j n) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have h3V : 6 * 3 + 2 <= V := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h3M) 2) hM
  have h2M : 2 <= M := Nat.le_trans (Nat.le_succ 2) h3M
  have h2V : 6 * 2 + 2 <= V := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h2M) 2) hM
  refine ⟨?_, hj, hn, fun i hi => ?_⟩
  · exact Eq.mpr (congrArg (fun x : Nat => (cV (vcN x)).length <= V) (den_aNT j n r))
      (Found.Pnp3002.nb M V hM _ (ha _ (Nat.le_refl _)))
  · rw [st_aN n r i]
    have hS : Nat.le (Nat.add (Nat.mul 3 (Nat.mul (LibAccFoldI.aN i (den n r)) (LibAccFoldI.aN i (den n r))))
        (Nat.mul 2 (Nat.mul (Nat.mul (LibAccFoldI.aN i (den n r)) (LibAccFoldI.aN i (den n r))) (LibAccFoldI.aN i (den n r))))) M :=
      Eq.mpr (congrArg (fun x : Nat => Nat.le x M)
        ((congrArg (fun a => Nat.add (Nat.mul 3 (Nat.mul a a)) (Nat.mul 2 (Nat.mul (Nat.mul a a) a))) (aN_nrec (den n r) i)).symm.trans
          (aN_nrec (den n r) (i + 1)))) (ha (i + 1) hi)
    have haM : Nat.le (LibAccFoldI.aN i (den n r)) M := ha i (Nat.le_of_lt hi)
    have h3aa := Nat.le_trans (Nat.le_add_right _ _) hS
    have h2aaa := Nat.le_trans (Nat.le_add_left _ _) hS
    have haa := Nat.le_trans (Found.Pnp196.le_three _) h3aa
    have haaa := Nat.le_trans (Found.Pnp130.le_two_mul _) h2aaa
    let env : Env (Ty.nat :: Ty.nat :: G) := Env.cons (t := .nat) (LibAccFoldI.aN i (den n r)) (Env.cons (t := .nat) i r)
    have va : VB V (Tm.var (G := Ty.nat :: Ty.nat :: G) .z) env := Found.Pnp3002.nb M V hM _ haM
    have dMM : den (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) env =
        Nat.mul (LibAccFoldI.aN i (den n r)) (LibAccFoldI.aN i (den n r)) := den_mulT _ _ _
    have vM : VB V (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) env :=
      Found.Pnp3163.vb_mulT M V h3 (.var .z) (.var .z) env va va haM haa
    have vA : VB V (mulT (numT 3) (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z))) env :=
      Found.Pnp3163.vb_mulT M V h3 _ _ env (Found.Pnp3405.vb_numT V env 3 h3V) vM
        (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_numT env 3)) h3M)
        (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (congr (congrArg Nat.mul (den_numT env 3)) dMM)) h3aa)
    have dA : den (mulT (numT 3) (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z))) env =
        Nat.mul 3 (Nat.mul (LibAccFoldI.aN i (den n r)) (LibAccFoldI.aN i (den n r))) :=
      (den_mulT _ _ _).trans (congr (congrArg Nat.mul (den_numT env 3)) dMM)
    have vC : VB V (mulT (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) (.var .z)) env :=
      Found.Pnp3163.vb_mulT M V h3 _ _ env vM va (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) dMM) haa)
        (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul x (LibAccFoldI.aN i (den n r))) M) dMM) haaa)
    have dC : den (mulT (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) (.var .z)) env =
        Nat.mul (Nat.mul (LibAccFoldI.aN i (den n r)) (LibAccFoldI.aN i (den n r))) (LibAccFoldI.aN i (den n r)) :=
      (den_mulT _ _ _).trans (congrArg (fun x => Nat.mul x (LibAccFoldI.aN i (den n r))) dMM)
    have vD : VB V (mulT (numT 2) (mulT (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) (.var .z))) env :=
      Found.Pnp3163.vb_mulT M V h3 _ _ env (Found.Pnp3405.vb_numT V env 2 h2V) vC
        (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_numT env 2)) h2M)
        (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (congr (congrArg Nat.mul (den_numT env 2)) dC)) h2aaa)
    have dD : den (mulT (numT 2) (mulT (mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) (.var .z))) env =
        Nat.mul 2 (Nat.mul (Nat.mul (LibAccFoldI.aN i (den n r)) (LibAccFoldI.aN i (den n r))) (LibAccFoldI.aN i (den n r))) :=
      (den_mulT _ _ _).trans (congr (congrArg Nat.mul (den_numT env 2)) dC)
    exact Found.Pnp3002.vb_add M V hM _ _ env vA vD
      (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (congr (congrArg Nat.add dA) dD)) hS)

/-- **the double depth.** -/
theorem vb_depth2T (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V)
    (h2M : 2 <= M) (N : Tm G .nat) (r : Env G) (hN : VB V N r) (h2N : Nat.le (Nat.mul 2 (den N r)) M)
    (hB1 : (Nat.mul 2 (den N r) + Nat.mul 2 (den N r) + 2) + (Nat.mul 2 (den N r) + Nat.mul 2 (den N r) + 2) <= M)
    (hB2 : (LibAccAmpDepth.depth (Nat.mul 2 (den N r)) + LibAccAmpDepth.depth (Nat.mul 2 (den N r)) + 2) +
      (LibAccAmpDepth.depth (Nat.mul 2 (den N r)) + LibAccAmpDepth.depth (Nat.mul 2 (den N r)) + 2) <= M) :
    VB V (depth2T N) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have h2V : 6 * 2 + 2 <= V := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h2M) 2) hM
  have d1 : den (mulT (numT 2) N) r = Nat.mul 2 (den N r) :=
    (den_mulT _ _ _).trans (congrArg (fun x => Nat.mul x (den N r)) (den_numT r 2))
  have v1 : VB V (mulT (numT 2) N) r :=
    Found.Pnp3163.vb_mulT M V h3 _ _ r (Found.Pnp3405.vb_numT V r 2 h2V) hN
      (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (den_numT r 2)) h2M)
      (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul x (den N r)) M) (den_numT r 2)) h2N)
  have v2 : VB V (depthT (mulT (numT 2) N)) r := Found.Pnp3486.vb_depthT V M h8 hM hS _ r v1 _ d1 hB1
  show VB V (depthT (depthT (mulT (numT 2) N))) r
  exact Found.Pnp3486.vb_depthT V M h8 hM hS _ r v2 _ ((den_depthT _ r).trans (congrArg LibAccAmpDepth.depth d1)) hB2

end Found.Pnp3508

#print axioms Found.Pnp3508.st_sq
#print axioms Found.Pnp3508.vb_sqNatT
#print axioms Found.Pnp3508.aN_step
#print axioms Found.Pnp3508.st_aN
#print axioms Found.Pnp3508.vb_aNT
#print axioms Found.Pnp3508.vb_depth2T

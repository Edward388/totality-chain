/-
  T330 piece 3242. found/Pnp3242 -- chain 3, step C3-7 s4 (TLA9f-18s-1): value bounds for the predecessor and the
  normalized-modulus term ngT (Pnp3126) that the front term uses. vb_predT: the predecessor of a value bounded by V is
  bounded. vb_ngT: ngT mb p = mapMT (scalT mb (predT p)) p has all values below V when the entries of mb and their
  products with p - 1 stay below M and p < M (vb_scalT Pnp3163, vb_mapMT Pnp3161).
    * pred_le, vb_predT, vb_ngT.
  CIC dependence: none.
-/
import found.Pnp3163
import found.Pnp3126
namespace Found.Pnp3242
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (predT den_pred)
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL)
open Found.Pnp3055 (mapMT)
open Found.Pnp3057 (scalT mulL den_scalT)
open Found.Pnp3126 (ngT)
open Found.Pnp3159 (le3)

variable {G : List Ty}

theorem pred_le : forall n : Nat, Nat.pred n <= n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ n

theorem vb_predT (V : Nat) (a : Tm G .nat) (r : Env G) (ha : VB V a r) (hs : Nat.add (Nat.mul 6 (den a r)) 2 <= V) :
    VB V (predT a) r := by
  refine ⟨?_, ha, Nat.le_trans (cvN_le 0 (den a r) (Nat.zero_le _)) hs, fun i hi => ?_⟩
  · show (cV (vc .nat (den (predT a) r))).length <= V
    rw [den_pred]
    exact Nat.le_trans (cvN_le _ (den a r) (pred_le _)) hs
  · show (cV (vc .nat i)).length <= V
    exact Nat.le_trans (cvN_le i (den a r) (hi ▸ Nat.le_succ i)) hs

/-- **the normalized modulus term has bounded values.** -/
theorem vb_ngT (M N V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (mb : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (q : Nat)
    (hmb : VB V mb r) (hpv : VB V p r) (hp : den p r = q + 1) (hP1 : Nat.lt (q + 1) M)
    (hmbB : allB M (den mb r)) (hmbN : (den mb r).length <= N) (hxc : forall x, List.Mem x (den mb r) -> Nat.mul x q <= M)
    (hB2 : allB M (mulL q (den mb r))) (hN2 : (mulL q (den mb r)).length <= N) :
    VB V (ngT mb p) r := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hdp : den (predT p) r = q := by rw [den_pred, hp]; rfl
  have hpr : VB V (predT p) r :=
    vb_predT V p r hpv (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt (hp ▸ hP1))) 2) hM)
  have hsc : VB V (scalT mb (predT p)) r :=
    Found.Pnp3163.vb_scalT M N V h3 hW mb (predT p) r hmb hpr
      (Nat.le_trans (Nat.le_of_eq hdp) (Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hP1))) hmbB
      (fun x hx => Nat.le_trans (Nat.le_of_eq (congrArg (Nat.mul x) hdp)) (hxc x hx)) hmbN
  have hden : den (scalT mb (predT p)) r = mulL q (den mb r) := by rw [den_scalT, hdp]
  exact Found.Pnp3161.vb_mapMT M N V h8 h3 hW (scalT mb (predT p)) p r hsc hpv (hp ▸ Nat.zero_lt_succ q) (hp ▸ hP1)
    (hden ▸ hB2) (hden ▸ hN2)

end Found.Pnp3242

#print axioms Found.Pnp3242.pred_le
#print axioms Found.Pnp3242.vb_predT
#print axioms Found.Pnp3242.vb_ngT

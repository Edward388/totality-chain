/-
  T330 piece 1196. found/Pnp1196 -- the simulator with the pre-check runs to the end (route (a)-2,
  PNP_MAP note 91 progress 15, step (s5): sim_pass and sim_fail of Pnp1193 for the program uq2 of
  Pnp1194 with the universal check of Pnp1195; register 35 starts empty, so its bound is 0. If the
  input length is at least sp (T' + 1) Z 28, the output is false exactly when the condition CondC of
  the universal check holds, within 1 + SB2 + PB + univP + (M + univP + 3) steps; if it is below,
  the output is true within 1 + SB2 + (B8 + Af 28 n + Bf 28) + (SB2 + 3) steps).

  CondC, diag_pass, diag_fail.
    * CondC; diag_pass, diag_fail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1195

namespace Found.Pnp1196

open Found.Pnp760 (unA)
open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp885 (Valid)
open Found.Pnp957 (decL)
open Found.Pnp961 (InP)
open Found.Pnp973 (FmtC)
open Found.Pnp779 (lead)
open Found.Pnp925 (RdAgree)
open Found.Pnp828 (passE)
open Found.Pnp1000 (efP)
open Found.Pnp1095 (rgB)
open Found.Pnp1158 (fullP)
open Found.Pnp1159 (univP)
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp1174 (sumF)
open Found.Pnp1181 (sp)
open Found.Pnp1189 (Af Bf)
open Found.Pnp1190 (B8)
open Found.Pnp1193 (nf SB2 PB sim_pass sim_fail)
open Found.Pnp1194 (uq2 uq2_S)
open Found.Pnp1195 (uq2_univP)

/-- The condition of the universal check. -/
def CondC (xs : List (List Bool)) (w : Nat) (s : List Bool) (P : List IIns) (K : Nat) (xsim : List (List Bool)) (T' : Nat) : Prop :=
  ((((FmtC xs 3 w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = 2) /\
    ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
    forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true)

section
variable (xs : List (List Bool)) (w K a c : Nat) (P' : List IIns) (T' : Nat) (rest : List Bool)
  (hk : nthS xs 0 = some (encP (nf w K a c P') (unA (T' + 1) rest)))

include hk in
theorem diag_pass (s : List Bool) (hs : nthS xs 3 = some s) (hPw : (nf w K a c P').length <= w)
    (Pf cf : Nat) (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf) (hTf : (T' + 1) * (w + 2) <= Pf)
    (xsim : List (List Bool)) (hRd : forall p1 ins p2, nf w K a c P' = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins)
    (M S0 cb Sx : Nat)
    (hE : forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (hSx : (T' + 1) * (cb + 2) + 1 + (T' + 1) <= Sx)
    (hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < T' + 1 -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
      (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCoreP S0 m (decL w s t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)
    (hMx : M + fullP (nf w K a c P') T' w cf M 0 + rgB M (fullP (nf w K a c P') T' w cf M 0) K <= Sx)
    (hM : SB2 w K a c (nf w K a c P') (T' + 1) + (((nf w K a c P').length + sumF (nf w K a c P') + 2) + (T' + 1)) <= M)
    (e : Nat)
    (he : sp (T' + 1) ((nf w K a c P').length + sumF (nf w K a c P') + 2) 28 + e = (encP (nf w K a c P') (unA (T' + 1) rest)).length) :
    (CondC xs w s (nf w K a c P') K xsim T' -> Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
        PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) 28 e +
        univP (nf w K a c P') T' w cf 0 M K cb Sx + (M + univP (nf w K a c P') T' w cf 0 M K cb Sx + 3) /\
        Found.Pnp799.IRuns xs uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = false) /\
    ((CondC xs w s (nf w K a c P') K xsim T' -> False) -> Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
        PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) 28 e +
        univP (nf w K a c P') T' w cf 0 M K cb Sx + (M + univP (nf w K a c P') T' w cf 0 M K cb Sx + 3) /\
        Found.Pnp799.IRuns xs uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = true) :=
  sim_pass xs uq2 0 1862 1904 122 2832 1888 1896 2631 2663 2606 2739 62 28 1808 1860 2860 122 uq2_S (Nat.le_refl 62)
    w K a c P' T' rest hk e he _ _ _ M hM
    (fun x0 hx0 h35 h9 hK => uq2_univP xs w T' s hs _ _ hk hPw x0 hx0 Pf cf hIf hTf 0
      (by rw [h35]; exact Nat.zero_le _) (by rw [h9]; exact Nat.zero_le _) K hK xsim hRd M S0 cb Sx hE hSx hcbK hMx)

include hk in
theorem diag_fail
    (hlt : (encP (nf w K a c P') (unA (T' + 1) rest)).length <
      sp (T' + 1) ((nf w K a c P').length + sumF (nf w K a c P') + 2) 28) :
    Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
      (B8 (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1)
          ((nf w K a c P').length + sumF (nf w K a c P') + 2) 28 +
        (Af 28 * (encP (nf w K a c P') (unA (T' + 1) rest)).length + Bf 28)) +
      (SB2 w K a c (nf w K a c P') (T' + 1) + 3) /\
      Found.Pnp799.IRuns xs uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = true :=
  sim_fail xs uq2 0 1862 1904 122 2832 1888 1896 2631 2663 2606 2739 62 28 1808 1860 2860 122 uq2_S (Nat.le_refl 62)
    w K a c P' T' rest hk hlt

end

end Found.Pnp1196

#print axioms Found.Pnp1196.diag_pass
#print axioms Found.Pnp1196.diag_fail

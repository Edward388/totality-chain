/-
  T330 piece 1966. found/Pnp1966 -- the J count of the witness in unary (route (a)-2, concrete checker H10-m):
  CntRdL reads the count field at position 0 (one field reader of Pnp1336 with an empty position) into D and
  turns it into unary in u (BUAt of Pnp1323). cntrd_run: from a field group G with the width supply and empty
  work registers and empty D, t, u, v, the run reaches the end with u = onesL (binV (fN xs k 0 W 0)), the
  count of the J list that the J prelude (Pnp1452) uses, and every register outside the group G .. G + 4 and
  D, t, u, v kept. The checker head uses it for the count copy nJs (the J prelude itself does not say what Jn
  holds when the list is empty).

  CntRdL, CntRdL_len, cntrd_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1965

namespace Found.Pnp1966

set_option autoImplicit false

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1921 (CodeAt)

def CntRdL (o k G D t u v : Nat) : List IIns :=
  Found.Pnp1929.FldsAtL o k G (fun _ => D) 1 ++ Found.Pnp1922.BUAtL (o + 25) D t u v (o + 44)

theorem CntRdL_len (o k G D t u v : Nat) : (CntRdL o k G D t u v).length = 44 := by
  unfold CntRdL
  rw [Found.Pnp668.len_app, Found.Pnp1929.FldsAtL_len]
  rfl

theorem cntrd_run (xs : List (List Bool)) (q : List IIns) (o k G D t u v W : Nat)
    (h : CodeAt q o (CntRdL o k G D t u v))
    (hDG : forall j, j <= 4 -> Nat.beq D (G + j) = false) (hd : Found.Pnp1323.Dist4 D t u v)
    (htG : forall j, j <= 4 -> Nat.beq t (G + j) = false) (huG : forall j, j <= 4 -> Nat.beq u (G + j) = false)
    (hvG : forall j, j <= 4 -> Nat.beq v (G + j) = false)
    (x : Nat -> List Bool) (h0 : x (G + 0) = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = [])
    (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) (xD : x D = []) (xt : x t = []) (xu : x u = []) (xv : x v = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 44) y /\
      y u = onesL (binV (Found.Pnp1430.fN xs k 0 W 0)) /\
      forall i, (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false -> Nat.beq i t = false ->
        Nat.beq i u = false -> Nat.beq i v = false -> y i = x i := by
  have s := Found.Pnp1929.code_app q o _ _ h
  have r2 := Found.Pnp1929.code_eq q _ (o + 25) _ (by rw [Found.Pnp1929.FldsAtL_len]) s.2
  obtain ⟨N1, y1, _, R1, _, _, _, _, _, hD1, k1⟩ := Found.Pnp1336.flds_run xs q o k G (fun _ => D) W 1
    (Found.Pnp1929.FldsAt_of_code q o k G (fun _ => D) 1 s.1) (fun _ j _ hj => hDG j hj)
    (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i)) [] x h0 h1 h2 h3 h4
  have yD : y1 D = Found.Pnp1430.fN xs k 0 W 0 := by
    have t0 := hD1 0 (Nat.succ_pos 0)
    rw [xD] at t0
    exact t0
  have yt : y1 t = [] := (k1 t htG (fun _ _ => Found.Pnp1289.hcd' t D hd.st)).trans xt
  have yu : y1 u = [] := (k1 u huG (fun _ _ => Found.Pnp1289.hcd' u D hd.su)).trans xu
  have yv : y1 v = [] := (k1 v hvG (fun _ _ => Found.Pnp1289.hcd' v D hd.sv)).trans xv
  obtain ⟨N2, z, _, R2, _, _, zu, _, k2⟩ := Found.Pnp1323.bu_run xs q (o + 25) D t u v (o + 44)
    (Found.Pnp1922.BUAt_of_code q (o + 25) D t u v (o + 44) r2) hd _ y1 yD yt yu yv
  refine ⟨N1 + N2, z, iruns_seq xs q N1 N2 o (o + 25 * 1) (o + 44) x y1 z R1 R2, zu, fun i hG hiD hit hiu hiv => ?_⟩
  rw [k2 i hiD hit hiu hiv]
  exact k1 i hG (fun _ _ => hiD)

end Found.Pnp1966

#print axioms Found.Pnp1966.CntRdL
#print axioms Found.Pnp1966.CntRdL_len
#print axioms Found.Pnp1966.cntrd_run

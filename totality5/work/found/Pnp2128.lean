/-
  T330 piece 2128. found/Pnp2128 -- one last-toucher branch from start to verdict (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): for a fixed register r and slot bit e, the branch loads the
  registers (LoadAt, Pnp2127, pointer bits Wps (2 r + e) and register bits psK r), pops the flag bit of the
  claim cell (an empty cell counts as flag false and value 0) and runs the decision tree (LckAt,
  Pnp2126) from the entry of the flag. branch_run: the run ends at Acc when lckZ xs k psK Wps s W r e j w'
  (Pnp2101) is true and at Rej when it is false, for j and w' the values of the registers J and Wr.

  branch_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2127
import found.Pnp2101

namespace Found.Pnp2128

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL incL binV_inc)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp2098 (ltB LCkB)
open Found.Pnp2123 (tB)
open Found.Pnp2125 (Reach)
open Found.Pnp2126 (Dis Inv LckAt lck_dec)
open Found.Pnp2127 (LDis LoadAt load_run)

theorem branch_run (xs : List (List Bool)) (q : List IIns) (o k Sw Ss G J P U Nr Jk H T Wr r e o1 o2 o3 : Nat)
    (oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat) (psK Wps : Nat -> List Bool)
    (hl : LoadAt q o k Sw Ss G J P U Nr Jk H e o1 o2 o3 (Wps (2 * r + e)) (psK r))
    (hp : inthI q o3 = some (.base (.pop U oF oF oT)))
    (hk : LckAt q k Ss Sw G Jk T U Wr Nr H oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej (psK r))
    (d : LDis G J P U Nr Jk H Sw Ss) (dd : Dis G T Ss Sw Jk U Wr Nr H)
    (hWJ : Nat.beq Wr J = false) (hWP : Nat.beq Wr P = false) (hTJ : Nat.beq T J = false) (hTP : Nat.beq T P = false)
    (hTN : Nat.beq T Nr = false)
    (s W : Nat) (jl wl : List Bool) (x : Nat -> List Bool)
    (hJ : x J = jl) (hWr : x Wr = wl) (hW : x Sw = onesL W) (hS : x Ss = onesL s) (hP : x P = []) (hU : x U = [])
    (hN : x Nr = []) (hK : x Jk = []) (hH : x H = []) (hT : x T = [])
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (tB (Found.Pnp2101.lckZ xs k psK Wps s W r e (binV jl) (binV wl)) Acc Rej) y /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false -> Nat.beq i P = false ->
        Nat.beq i U = false -> Nat.beq i Nr = false -> Nat.beq i Jk = false -> Nat.beq i H = false -> Nat.beq i Sw = false ->
        Nat.beq i Ss = false -> y i = x i) /\
      N <= 64 * (jl.length + W + (Wps (2 * r + e)).length + 1) + ((7 * jl.length + 2) + ((6 * jl.length + 3) +
        (64 * (jl.length + 1 + (psK r).length + s + W + 1) + e * (6 * (W + e) + 3)))) + (1 +
        ((9 * ((jl.length + wl.length + W + e + 1) + (jl.length + wl.length + W + e + 1)) + 6) +
        ((64 * ((jl.length + wl.length + W + e + 1) + (psK r).length + s + W + 1) + (9 * ((jl.length + wl.length + W + e + 1) + W) + 6) + (W + 1)) +
        ((9 * ((jl.length + wl.length + W + e + 1) + (jl.length + wl.length + W + e + 1)) + 6) +
        ((9 * ((jl.length + wl.length + W + e + 1) + (jl.length + wl.length + W + e + 1)) + 6) +
        ((64 * ((jl.length + wl.length + W + e + 1) + (psK r).length + s + W + 1) + (9 * ((jl.length + wl.length + W + e + 1) + W) + 6) + (W + 1)) + 0)))))) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  obtain ⟨N1, y1, b1, R1, yU, yN, yH, lH0, yJ, yW, yS, yP, yK, yG1, yG2, yG3, yG4, k1⟩ := load_run xs q o k Sw Ss G J P U Nr Jk H e
    o1 o2 o3 (Wps (2 * r + e)) (psK r) hl d W s jl x hJ hW hS hP hU hN hK hH h1 h2 h3 h4
  have yWr : y1 Wr = wl := by
    rw [k1 Wr dd.gWr hWJ hWP (hcd' _ _ dd.uWr) dd.wNr dd.wJk dd.wH dd.wSw dd.wSs]; exact hWr
  have yT : y1 T = [] := by
    rw [k1 T dd.gT hTJ hTP (hcd' _ _ dd.uT) hTN (hcd' _ _ dd.jT) (hcd' _ _ dd.hT) (hcd' _ _ dd.wT') (hcd' _ _ dd.sT)]; exact hT
  have lw : wl.length <= jl.length + wl.length + W + e + 1 :=
    Nat.le_trans (Nat.le_add_left _ jl.length) (Nat.le_trans (Nat.le_add_right _ W) (Nat.le_trans (Nat.le_add_right _ e)
      (Nat.le_add_right _ 1)))
  have ln : (incL jl).length <= jl.length + wl.length + W + e + 1 := by
    have e1 : jl.length + wl.length + W + e + 1 = jl.length + 1 + (wl.length + W + e) := by lib_nat
    rw [e1]; exact Nat.le_trans (Found.Pnp804.len_incL jl) (Nat.le_add_right _ _)
  have lH : (y1 H).length <= jl.length + wl.length + W + e + 1 := by
    have e1 : jl.length + wl.length + W + e + 1 = W + e + (jl.length + wl.length + 1) := by lib_nat
    rw [e1]; exact Nat.le_trans lH0 (Nat.le_add_right _ _)
  have hval : forall (fl : Bool) (ul : List Bool), Found.Pnp1466.decC (rdL xs k (binV (rA (Wps (2 * r + e))
      (Found.Pnp1385.bitsW W (binV jl + 1)))) W []) = (fl, binV ul) ->
      Found.Pnp2101.lckZ xs k psK Wps s W r e (binV jl) (binV wl) =
      LCkB (fun m => Nat.ble (Found.Pnp2100.hiR xs k psK s W r m) (binV (y1 H))) (binV (incL jl)) fl (binV ul) (binV wl) := by
    intro fl ul hc
    show LCkB (fun m => Nat.ble (Found.Pnp2100.hiR xs k psK s W r m) (Found.Pnp2100.hiR xs k psK s W r (binV jl + 1) + e))
      (binV jl + 1) (Found.Pnp1466.decC (rdL xs k (binV (rA (Wps (2 * r + e)) (Found.Pnp1385.bitsW W (binV jl + 1)))) W [])).1
      (Found.Pnp1466.decC (rdL xs k (binV (rA (Wps (2 * r + e)) (Found.Pnp1385.bitsW W (binV jl + 1)))) W [])).2 (binV wl) = _
    rw [hc, yH, Found.Pnp2122.hir_val, binV_inc]
  have lenC : (rdL xs k (binV (rA (Wps (2 * r + e)) (Found.Pnp1385.bitsW W (binV jl + 1)))) W []).length = W :=
    Found.Pnp1339.len_rdL _ _ _ _
  have fin : forall (fl : Bool) (ul : List Bool) (y2 : Nat -> List Bool),
      ul.length <= jl.length + wl.length + W + e + 1 ->
      Inv G T Ss Sw Jk U Wr Nr H s W ul wl (incL jl) (y1 H) y2 ->
      IRuns xs q 1 o3 y1 (tB fl oT oF) y2 -> (forall i, Nat.beq i U = false -> y2 i = y1 i) ->
      Found.Pnp1466.decC (rdL xs k (binV (rA (Wps (2 * r + e)) (Found.Pnp1385.bitsW W (binV jl + 1)))) W []) = (fl, binV ul) ->
      Exists fun N => Exists fun y => IRuns xs q N o x (tB (Found.Pnp2101.lckZ xs k psK Wps s W r e (binV jl) (binV wl)) Acc Rej) y /\
        (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i J = false -> Nat.beq i P = false ->
        Nat.beq i U = false -> Nat.beq i Nr = false -> Nat.beq i Jk = false -> Nat.beq i H = false -> Nat.beq i Sw = false ->
        Nat.beq i Ss = false -> y i = x i) /\
        N <= 64 * (jl.length + W + (Wps (2 * r + e)).length + 1) + ((7 * jl.length + 2) + ((6 * jl.length + 3) +
        (64 * (jl.length + 1 + (psK r).length + s + W + 1) + e * (6 * (W + e) + 3)))) + (1 +
        ((9 * ((jl.length + wl.length + W + e + 1) + (jl.length + wl.length + W + e + 1)) + 6) +
        ((64 * ((jl.length + wl.length + W + e + 1) + (psK r).length + s + W + 1) + (9 * ((jl.length + wl.length + W + e + 1) + W) + 6) + (W + 1)) +
        ((9 * ((jl.length + wl.length + W + e + 1) + (jl.length + wl.length + W + e + 1)) + 6) +
        ((9 * ((jl.length + wl.length + W + e + 1) + (jl.length + wl.length + W + e + 1)) + 6) +
        ((64 * ((jl.length + wl.length + W + e + 1) + (psK r).length + s + W + 1) + (9 * ((jl.length + wl.length + W + e + 1) + W) + 6) + (W + 1)) + 0)))))) := by
    intro fl ul y2 lu hI R2 hy2 hc
    obtain ⟨N3, y3, b3, R3, k3⟩ := lck_dec (xs := xs) (q := q) (k := k) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := W) (L := jl.length + wl.length + W + e + 1) (u := ul) (w := wl) (n := incL jl) (h := y1 H) (ps := psK r) (d := dd) (lh := lH) psK r rfl oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej hk lu lw ln fl y2 hI
    rw [hval fl ul hc]
    exact ⟨N1 + (1 + N3), y3, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 1 N3 _ _ _ _ _ _ R2 R3),
      fun i hG a b c f g hh w s' => by rw [k3 i, hy2 i c]; exact k1 i hG a b c f g hh w s',
      Nat.add_le_add b1 (Nat.add_le_add_left b3 1)⟩
  cases hc : rdL xs k (binV (rA (Wps (2 * r + e)) (Found.Pnp1385.bitsW W (binV jl + 1)))) W [] with
  | nil =>
    rw [hc] at yU
    have R2 := Found.Pnp801.irun1_pop_nil xs q o3 U oF oF oT hp y1 yU
    exact fin false [] y1 (Nat.zero_le _) ⟨yU, yWr, yN, rfl, yS, yW, yK, yT, yG1, yG2, yG3, yG4⟩ R2 (fun _ _ => rfl) (by rw [hc]; rfl)
  | cons b t =>
    rw [hc] at yU
    have R2 := Found.Pnp801.irun1_pop_cons xs q o3 U oF oF oT hp y1 b t yU
    have eb : Found.Pnp70.bsel b oT oF = tB b oT oF := by cases b <;> rfl
    rw [eb] at R2
    have lt : t.length <= jl.length + wl.length + W + e + 1 := by
      have a : (b :: t).length = W := by rw [<- hc]; exact lenC
      have e1 : jl.length + wl.length + W + e + 1 = W + (jl.length + wl.length + e + 1) := by lib_nat
      rw [e1]
      exact Nat.le_trans (Nat.le_trans (Nat.le_succ t.length) (Nat.le_of_eq a)) (Nat.le_add_right _ _)
    have ou : forall i, Nat.beq i U = false -> upd y1 U t i = y1 i := fun i h => upd_other y1 U i t h
    refine fin b t (upd y1 U t) lt ⟨upd_same y1 U t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ R2 ou (by rw [hc]; rfl)
    · rw [ou Wr (hcd' _ _ dd.uWr)]; exact yWr
    · rw [ou Nr (hcd' _ _ dd.uNr)]; exact yN
    · rw [ou H (hcd' _ _ dd.uH)]
    · rw [ou Ss (hcd' _ _ dd.uSs)]; exact yS
    · rw [ou Sw (hcd' _ _ dd.uSw)]; exact yW
    · rw [ou Jk (hcd' _ _ dd.uJk)]; exact yK
    · rw [ou T (hcd' _ _ dd.uT)]; exact yT
    · rw [ou (G + 1) (hcd' _ _ (dd.gU 1 l1 u1))]; exact yG1
    · rw [ou (G + 2) (hcd' _ _ (dd.gU 2 l2 u2))]; exact yG2
    · rw [ou (G + 3) (hcd' _ _ (dd.gU 3 l3 u3))]; exact yG3
    · rw [ou (G + 4) (hcd' _ _ (dd.gU 4 l4 u4))]; exact yG4

end Found.Pnp2128

#print axioms Found.Pnp2128.branch_run

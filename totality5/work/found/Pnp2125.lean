/-
  T330 piece 2125. found/Pnp2125 -- tests that leave every register as it was (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): the comparison LtCpAt (Pnp2123) and the predicate value PAt
  (Pnp2124) end with their work registers empty again and every other register kept, so when the work
  registers start empty the run changes no register at all (lt_id, p_id). A decision made of such tests
  is a tree: Reach Inv o c K says that from any registers satisfying Inv the run from o reaches
  Acc when c is true and Rej when c is false within K steps without changing a register. A test at o
  followed by decisions on each of its exits is again a decision (branch); Acc and Rej themselves are
  decisions with no steps (stop_acc, stop_rej).

  g4, lt_id, p_id, Reach, branch, stop_acc, stop_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2124

namespace Found.Pnp2125

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp2098 (ltB)
open Found.Pnp2123 (tB LtCpAt lt_run)
open Found.Pnp2124 (PAt p_run)

theorem g4 (i G : Nat) (h1 : Nat.beq i (G + 1) = false) (h2 : Nat.beq i (G + 2) = false) (h3 : Nat.beq i (G + 3) = false)
    (h4 : Nat.beq i (G + 4) = false) : forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false
  | 0, a, _ => absurd a (Nat.not_succ_le_zero 0)
  | 1, _, _ => h1
  | 2, _, _ => h2
  | 3, _, _ => h3
  | 4, _, _ => h4
  | _ + 5, _, b => absurd b (Nat.not_succ_le_self 4 |> fun h' => fun hb => h' (Nat.le_trans (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))) hb))

/-- Either i is r, or it differs from r. -/
theorem split (i r : Nat) {P : Prop} (h1 : i = r -> P) (h2 : Nat.beq i r = false -> P) : P := by
  cases c : Nat.beq i r with
  | true => exact h1 (Nat.eq_of_beq_eq_true c)
  | false => exact h2 c

theorem lt_id (xs : List (List Bool)) (q : List IIns) (o A B T1 T2 t Y Nn : Nat) (he : LtCpAt q o A B T1 T2 t Y Nn)
    (hAB : Nat.beq A B = false) (hA1 : Nat.beq A T1 = false) (hA2 : Nat.beq A T2 = false) (hAt : Nat.beq A t = false)
    (hB1 : Nat.beq B T1 = false) (hB2 : Nat.beq B T2 = false) (hBt : Nat.beq B t = false)
    (h12 : Nat.beq T1 T2 = false) (h1t : Nat.beq T1 t = false) (h2t : Nat.beq T2 t = false)
    (x : Nat -> List Bool) (h1 : x T1 = []) (h2 : x T2 = []) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 9 * ((x A).length + (x B).length) + 6 /\
      IRuns xs q N o x (tB (ltB (binV (x A)) (binV (x B))) Y Nn) y /\ forall i, y i = x i := by
  obtain ⟨N, y, b, R, yA, yB, y1, y2, yt, k⟩ := lt_run xs q o A B T1 T2 t Y Nn he hAB hA1 hA2 hAt hB1 hB2 hBt h12 h1t h2t
    (x A) (x B) x rfl rfl h1 h2 ht
  refine ⟨N, y, b, R, fun i => ?_⟩
  exact split i A (fun e => by rw [e]; exact yA) fun a =>
    split i B (fun e => by rw [e]; exact yB) fun bb =>
    split i T1 (fun e => by rw [e, y1, h1]) fun c =>
    split i T2 (fun e => by rw [e, y2, h2]) fun d =>
    split i t (fun e => by rw [e, yt, ht]) fun f => k i a bb c d f

theorem p_id (xs : List (List Bool)) (q : List IIns) (o k Ss Sw G M Jk T H PT PF : Nat) (ps : List Bool)
    (he : PAt q o k Ss Sw G M Jk T H PT PF ps)
    (hM : forall j, 1 <= j -> j <= 4 -> Nat.beq M (G + j) = false)
    (hSs : forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false)
    (hSw : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false)
    (hJk : forall j, 1 <= j -> j <= 4 -> Nat.beq Jk (G + j) = false)
    (hT : forall j, 1 <= j -> j <= 4 -> Nat.beq T (G + j) = false)
    (hH : forall j, 1 <= j -> j <= 4 -> Nat.beq H (G + j) = false)
    (hMSs : Nat.beq M Ss = false) (hMSw : Nat.beq M Sw = false) (hMJk : Nat.beq M Jk = false) (hMT : Nat.beq M T = false)
    (hSsSw : Nat.beq Ss Sw = false) (hSsJk : Nat.beq Ss Jk = false) (hSsT : Nat.beq Ss T = false)
    (hSwJk : Nat.beq Sw Jk = false) (hSwT : Nat.beq Sw T = false) (hJkT : Nat.beq Jk T = false)
    (hHM : Nat.beq H M = false) (hHSs : Nat.beq H Ss = false) (hHSw : Nat.beq H Sw = false) (hHJk : Nat.beq H Jk = false)
    (hHT : Nat.beq H T = false)
    (s wh : Nat) (x : Nat -> List Bool) (hs : x Ss = onesL s) (hw : x Sw = onesL wh) (hj : x Jk = [])
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) (ht : x T = []) :
    Exists fun N => Exists fun y =>
      N <= 64 * ((x M).length + ps.length + s + wh + 1) + (9 * ((x H).length + wh) + 6) + (wh + 1) /\
      IRuns xs q N o x (tB (Nat.ble (binV (rdL xs k (binV (rA ps (x M)) + s) wh [])) (binV (x H))) PT PF) y /\
      forall i, y i = x i := by
  obtain ⟨N, y, b, R, yT, yM, yH, ySs, ySw, yJk, y1, y2, y3, y4, kk⟩ := p_run xs q o k Ss Sw G M Jk T H PT PF ps he
    hM hSs hSw hJk hT hH hMSs hMSw hMJk hMT hSsSw hSsJk hSsT hSwJk hSwT hJkT hHM hHSs hHSw hHJk hHT
    s wh (x M) (x H) x rfl hs hw hj rfl h1 h2 h3 h4 ht
  refine ⟨N, y, b, R, fun i => ?_⟩
  exact split i T (fun e => by rw [e, yT, ht]) fun a =>
    split i Ss (fun e => by rw [e, ySs, hs]) fun bb =>
    split i Sw (fun e => by rw [e, ySw, hw]) fun c =>
    split i Jk (fun e => by rw [e, yJk, hj]) fun d =>
    split i M (fun e => by rw [e]; exact yM) fun f =>
    split i H (fun e => by rw [e]; exact yH) fun g =>
    split i (G + 1) (fun e => by rw [e, y1, h1]) fun e1 =>
    split i (G + 2) (fun e => by rw [e, y2, h2]) fun e2 =>
    split i (G + 3) (fun e => by rw [e, y3, h3]) fun e3 =>
    split i (G + 4) (fun e => by rw [e, y4, h4]) fun e4 =>
    kk i (g4 i G e1 e2 e3 e4) a bb c d f g

section
variable (xs : List (List Bool)) (q : List IIns) (Acc Rej : Nat) (Inv : (Nat -> List Bool) -> Prop)

/-- A decision: from registers satisfying Inv, the run reaches Acc when c is true and Rej when c is false within
    K steps and changes no register. -/
def Reach (o : Nat) (c : Bool) (K : Nat) : Prop :=
  forall x, Inv x -> Exists fun N => Exists fun y => N <= K /\ IRuns xs q N o x (tB c Acc Rej) y /\ forall i, y i = x i

theorem branch (hI : forall x y : Nat -> List Bool, (forall i, y i = x i) -> Inv x -> Inv y)
    (o Y Nn B1 K : Nat) (b c : Bool)
    (hg : forall x, Inv x -> Exists fun N => Exists fun y => N <= B1 /\ IRuns xs q N o x (tB b Y Nn) y /\ forall i, y i = x i)
    (ht : b = true -> Reach xs q Acc Rej Inv Y c K) (hf : b = false -> Reach xs q Acc Rej Inv Nn c K) :
    Reach xs q Acc Rej Inv o c (B1 + K) := by
  intro x hx
  obtain ⟨N1, y1, b1, R1, k1⟩ := hg x hx
  have hy : Inv y1 := hI x y1 k1 hx
  cases hb : b with
  | true =>
    rw [hb] at R1
    obtain ⟨N2, y2, b2, R2, k2⟩ := ht hb y1 hy
    exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, fun i => by rw [k2 i, k1 i]⟩
  | false =>
    rw [hb] at R1
    obtain ⟨N2, y2, b2, R2, k2⟩ := hf hb y1 hy
    exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, fun i => by rw [k2 i, k1 i]⟩

theorem stop_acc : Reach xs q Acc Rej Inv Acc true 0 :=
  fun x _ => ⟨0, x, Nat.le_refl 0, ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem stop_rej : Reach xs q Acc Rej Inv Rej false 0 :=
  fun x _ => ⟨0, x, Nat.le_refl 0, ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem reach_mono (o : Nat) (c : Bool) (K K' : Nat) (h : K <= K') (r : Reach xs q Acc Rej Inv o c K) :
    Reach xs q Acc Rej Inv o c K' :=
  fun x hx => match r x hx with
    | ⟨N, y, b, R, k⟩ => ⟨N, y, Nat.le_trans b h, R, k⟩

end

end Found.Pnp2125

#print axioms Found.Pnp2125.g4
#print axioms Found.Pnp2125.split
#print axioms Found.Pnp2125.lt_id
#print axioms Found.Pnp2125.p_id
#print axioms Found.Pnp2125.branch
#print axioms Found.Pnp2125.stop_acc
#print axioms Found.Pnp2125.stop_rej
#print axioms Found.Pnp2125.reach_mono

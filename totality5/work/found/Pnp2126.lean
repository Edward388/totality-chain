/-
  T330 piece 2126. found/Pnp2126 -- the last-toucher decision for one register and slot (route (a)-2,
  concrete checker H10 step (v), part (E6) F4): with u, w', n = j + 1 and the bound h = hiR (j + 1) + e held
  in registers U, Wr, Nr, H, LckAt places the tests of LCkB (Pnp2098) as a tree of comparisons LtCpAt and
  predicate values PAt that change no register (Pnp2125). From the entry for the flag false the run tests
  w' < n and then p w'; from the entry for the flag true it tests u < n, p u, u < w', w' < n and p w'.
  lck_false, lck_true: each entry reaches Acc when the value of LCkB is true and Rej when it is false,
  within a fixed bound, changing no register; lck_dec puts both in the form LCkB P n fl u w' with
  P m = Nat.ble (hiR m) h (hir_val, Pnp2122).

  Dis, Inv, LckAt, inv_congr, lt_go, p_go, lck_false, lck_true, lck_dec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2125

namespace Found.Pnp2126

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp2098 (ltB LCkB)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2124 (PAt)
open Found.Pnp2125 (Reach branch stop_acc stop_rej reach_mono lt_id p_id)

/-- The registers are apart. -/
structure Dis (G T Ss Sw Jk U Wr Nr H : Nat) : Prop where
  gT : forall j, 1 <= j -> j <= 4 -> Nat.beq T (G + j) = false
  gSs : forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false
  gSw : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false
  gJk : forall j, 1 <= j -> j <= 4 -> Nat.beq Jk (G + j) = false
  gU : forall j, 1 <= j -> j <= 4 -> Nat.beq U (G + j) = false
  gWr : forall j, 1 <= j -> j <= 4 -> Nat.beq Wr (G + j) = false
  gNr : forall j, 1 <= j -> j <= 4 -> Nat.beq Nr (G + j) = false
  gH : forall j, 1 <= j -> j <= 4 -> Nat.beq H (G + j) = false
  uSs : Nat.beq U Ss = false
  uSw : Nat.beq U Sw = false
  uJk : Nat.beq U Jk = false
  uT : Nat.beq U T = false
  uH : Nat.beq U H = false
  uNr : Nat.beq U Nr = false
  uWr : Nat.beq U Wr = false
  wSs : Nat.beq Wr Ss = false
  wSw : Nat.beq Wr Sw = false
  wJk : Nat.beq Wr Jk = false
  wT : Nat.beq Wr T = false
  wH : Nat.beq Wr H = false
  wNr : Nat.beq Wr Nr = false
  hSs : Nat.beq H Ss = false
  hSw : Nat.beq H Sw = false
  hJk : Nat.beq H Jk = false
  hT : Nat.beq H T = false
  sSw : Nat.beq Ss Sw = false
  sJk : Nat.beq Ss Jk = false
  sT : Nat.beq Ss T = false
  wJk' : Nat.beq Sw Jk = false
  wT' : Nat.beq Sw T = false
  jT : Nat.beq Jk T = false

def Inv (G T Ss Sw Jk U Wr Nr H s wh : Nat) (u w n h : List Bool) (x : Nat -> List Bool) : Prop :=
  x U = u /\ x Wr = w /\ x Nr = n /\ x H = h /\ x Ss = onesL s /\ x Sw = onesL wh /\ x Jk = [] /\ x T = [] /\
    x (G + 1) = [] /\ x (G + 2) = [] /\ x (G + 3) = [] /\ x (G + 4) = []

theorem inv_congr (G T Ss Sw Jk U Wr Nr H s wh : Nat) (u w n h : List Bool) :
    forall x y : Nat -> List Bool, (forall i, y i = x i) -> Inv G T Ss Sw Jk U Wr Nr H s wh u w n h x ->
      Inv G T Ss Sw Jk U Wr Nr H s wh u w n h y := by
  intro x y e hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hx
  exact ⟨by rw [e]; exact a1, by rw [e]; exact a2, by rw [e]; exact a3, by rw [e]; exact a4, by rw [e]; exact a5,
    by rw [e]; exact a6, by rw [e]; exact a7, by rw [e]; exact a8, by rw [e]; exact a9, by rw [e]; exact a10,
    by rw [e]; exact a11, by rw [e]; exact a12⟩

/-- The predicate value on a register. -/
def pv (xs : List (List Bool)) (k s wh : Nat) (ps h l : List Bool) : Bool :=
  Nat.ble (binV (rdL xs k (binV (rA ps l) + s) wh [])) (binV h)

structure LckAt (q : List IIns) (k Ss Sw G Jk T U Wr Nr H oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat) (ps : List Bool) : Prop where
  f0 : LtCpAt q oF Wr Nr (G + 1) (G + 4) (G + 2) oF1 Acc
  f1 : PAt q oF1 k Ss Sw G Wr Jk T H Rej Acc ps
  t0 : LtCpAt q oT U Nr (G + 1) (G + 4) (G + 2) oT1 Rej
  t1 : PAt q oT1 k Ss Sw G U Jk T H oT2 Rej ps
  t2 : LtCpAt q oT2 U Wr (G + 1) (G + 4) (G + 2) oT3 Acc
  t3 : LtCpAt q oT3 Wr Nr (G + 1) (G + 4) (G + 2) oT4 Acc
  t4 : PAt q oT4 k Ss Sw G Wr Jk T H Rej Acc ps

section
variable (xs : List (List Bool)) (q : List IIns) (k Ss Sw G Jk T U Wr Nr H : Nat) (s wh L : Nat) (u w n h ps : List Bool)
  (d : Dis G T Ss Sw Jk U Wr Nr H)
  (lh : h.length <= L)

theorem lt_go (o A B Y Nn : Nat) (a b : List Bool) (he : LtCpAt q o A B (G + 1) (G + 4) (G + 2) Y Nn)
    (hAB : Nat.beq A B = false) (hA : forall j, 1 <= j -> j <= 4 -> Nat.beq A (G + j) = false)
    (hB : forall j, 1 <= j -> j <= 4 -> Nat.beq B (G + j) = false) (la : a.length <= L) (lb : b.length <= L)
    (ha : forall x, Inv G T Ss Sw Jk U Wr Nr H s wh u w n h x -> x A = a)
    (hb : forall x, Inv G T Ss Sw Jk U Wr Nr H s wh u w n h x -> x B = b) :
    forall x, Inv G T Ss Sw Jk U Wr Nr H s wh u w n h x -> Exists fun N => Exists fun y => N <= 9 * (L + L) + 6 /\
      IRuns xs q N o x (tB (ltB (binV a) (binV b)) Y Nn) y /\ forall i, y i = x i := by
  intro x hx
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  obtain ⟨N, y, bN, R, k1⟩ := lt_id xs q o A B (G + 1) (G + 4) (G + 2) Y Nn he hAB (hA 1 l1 u1) (hA 4 l4 u4) (hA 2 l2 u2)
    (hB 1 l1 u1) (hB 4 l4 u4) (hB 2 l2 u2) (hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl)))
    (hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))) (gg G 4 2 (Nat.le_of_ble_eq_true rfl)) x hx.2.2.2.2.2.2.2.2.1
    hx.2.2.2.2.2.2.2.2.2.2.2 hx.2.2.2.2.2.2.2.2.2.1
  rw [ha x hx, hb x hx] at bN R
  exact ⟨N, y, Nat.le_trans bN (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add la lb)) 6), R, k1⟩

include d lh in
theorem p_go (o M PT PF : Nat) (m : List Bool) (he : PAt q o k Ss Sw G M Jk T H PT PF ps)
    (hM : forall j, 1 <= j -> j <= 4 -> Nat.beq M (G + j) = false)
    (hMSs : Nat.beq M Ss = false) (hMSw : Nat.beq M Sw = false) (hMJk : Nat.beq M Jk = false) (hMT : Nat.beq M T = false)
    (hHM : Nat.beq H M = false) (lm : m.length <= L)
    (hm : forall x, Inv G T Ss Sw Jk U Wr Nr H s wh u w n h x -> x M = m) :
    forall x, Inv G T Ss Sw Jk U Wr Nr H s wh u w n h x -> Exists fun N => Exists fun y =>
      N <= 64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1) /\
      IRuns xs q N o x (tB (pv xs k s wh ps h m) PT PF) y /\ forall i, y i = x i := by
  intro x hx
  obtain ⟨_, _, _, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := hx
  obtain ⟨N, y, bN, R, k1⟩ := p_id xs q o k Ss Sw G M Jk T H PT PF ps he hM d.gSs d.gSw d.gJk d.gT d.gH
    hMSs hMSw hMJk hMT d.sSw d.sJk d.sT d.wJk' d.wT' d.jT hHM d.hSs d.hSw d.hJk d.hT s wh x x5 x6 x7 x9 x10 x11 x12 x8
  rw [hm x ⟨‹_›, ‹_›, ‹_›, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩, x4] at bN R
  refine ⟨N, y, Nat.le_trans bN ?_, R, k1⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right lm _) _) _) _)) (Nat.add_le_add_right (Nat.mul_le_mul_left 9
    (Nat.add_le_add_right lh _)) _)) _

include d lh in
theorem lck_false (oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat) (he : LckAt q k Ss Sw G Jk T U Wr Nr H oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej ps)
    (lw : w.length <= L) (ln : n.length <= L) :
    Reach xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) oF (!(ltB (binV w) (binV n)) || !(pv xs k s wh ps h w)) ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0)) := by
  apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oF oF1 Acc (9 * (L + L) + 6) ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0) (ltB (binV w) (binV n)) _ (lt_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) oF Wr Nr oF1 Acc w n he.f0 d.wNr d.gWr d.gNr lw ln (fun x hx => hx.2.1) (fun x hx => hx.2.2.1))
  · intro hb
    rw [hb]
    apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oF1 Rej Acc (64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) (0) (pv xs k s wh ps h w) _ (p_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) (k := k) (ps := ps) (d := d) (lh := lh) oF1 Wr Rej Acc w he.f1 d.gWr d.wSs d.wSw d.wJk d.wT (hcd' _ _ d.wH) lw (fun x hx => hx.2.1))
    · intro hb2
      rw [hb2]
      exact stop_rej xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h)
    · intro hb2
      rw [hb2]
      exact stop_acc xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h)
  · intro hb
    rw [hb]
    exact reach_mono xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) Acc true 0 _ (Nat.zero_le _) (stop_acc xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h))

include d lh in
theorem lck_true (oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat) (he : LckAt q k Ss Sw G Jk T U Wr Nr H oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej ps)
    (lu : u.length <= L) (lw : w.length <= L) (ln : n.length <= L) :
    Reach xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) oT (ltB (binV u) (binV n) && (pv xs k s wh ps h u && (!(ltB (binV u) (binV w) && ltB (binV w) (binV n)) || !(pv xs k s wh ps h w))))
      ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + ((9 * (L + L) + 6) + ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0))))) := by
  apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oT oT1 Rej (9 * (L + L) + 6) ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + ((9 * (L + L) + 6) + ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0)))) (ltB (binV u) (binV n)) _ (lt_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) oT U Nr oT1 Rej u n he.t0 d.uNr d.gU d.gNr lu ln (fun x hx => hx.1) (fun x hx => hx.2.2.1))
  · intro hb
    rw [hb]
    apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oT1 oT2 Rej (64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) ((9 * (L + L) + 6) + ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0))) (pv xs k s wh ps h u) _ (p_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) (k := k) (ps := ps) (d := d) (lh := lh) oT1 U oT2 Rej u he.t1 d.gU d.uSs d.uSw d.uJk d.uT (hcd' _ _ d.uH) lu (fun x hx => hx.1))
    · intro hb2
      rw [hb2]
      apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oT2 oT3 Acc (9 * (L + L) + 6) ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0)) (ltB (binV u) (binV w)) _ (lt_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) oT2 U Wr oT3 Acc u w he.t2 d.uWr d.gU d.gWr lu lw (fun x hx => hx.1) (fun x hx => hx.2.1))
      · intro hb3
        rw [hb3]
        apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oT3 oT4 Acc (9 * (L + L) + 6) ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0) (ltB (binV w) (binV n)) _ (lt_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) oT3 Wr Nr oT4 Acc w n he.t3 d.wNr d.gWr d.gNr lw ln (fun x hx => hx.2.1) (fun x hx => hx.2.2.1))
        · intro hb4
          rw [hb4]
          apply branch xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (inv_congr G T Ss Sw Jk U Wr Nr H s wh u w n h) oT4 Rej Acc (64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) (0) (pv xs k s wh ps h w) _ (p_go (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) (k := k) (ps := ps) (d := d) (lh := lh) oT4 Wr Rej Acc w he.t4 d.gWr d.wSs d.wSw d.wJk d.wT (hcd' _ _ d.wH) lw (fun x hx => hx.2.1))
          · intro hb5
            rw [hb5]
            exact stop_rej xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h)
          · intro hb5
            rw [hb5]
            exact stop_acc xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h)
        · intro hb4
          rw [hb4]
          exact reach_mono xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) Acc true 0 _ (Nat.zero_le _) (stop_acc xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h))
      · intro hb3
        rw [hb3]
        exact reach_mono xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) Acc true 0 _ (Nat.zero_le _) (stop_acc xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h))
    · intro hb2
      rw [hb2]
      exact reach_mono xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) Rej false 0 _ (Nat.zero_le _) (stop_rej xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h))
  · intro hb
    rw [hb]
    exact reach_mono xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) Rej false 0 _ (Nat.zero_le _) (stop_rej xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h))

include d lh in
theorem lck_dec (psK : Nat -> List Bool) (r : Nat) (hps : ps = psK r) (oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej : Nat)
    (he : LckAt q k Ss Sw G Jk T U Wr Nr H oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej ps)
    (lu : u.length <= L) (lw : w.length <= L) (ln : n.length <= L) (fl : Bool) :
    Reach xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) (tB fl oT oF)
      (LCkB (fun m => Nat.ble (Found.Pnp2100.hiR xs k psK s wh r m) (binV h)) (binV n) fl (binV u) (binV w)) ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + ((9 * (L + L) + 6) + ((9 * (L + L) + 6) + ((64 * (L + ps.length + s + wh + 1) + (9 * (L + wh) + 6) + (wh + 1)) + 0))))) := by
  have hp : forall l, pv xs k s wh ps h l = Nat.ble (Found.Pnp2100.hiR xs k psK s wh r (binV l)) (binV h) := by
    intro l
    show Nat.ble (binV (rdL xs k (binV (rA ps l) + s) wh [])) (binV h) = _
    rw [hps, Found.Pnp2122.hir_val]
  cases fl with
  | true =>
    have t := lck_true (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) (k := k) (ps := ps) (d := d) (lh := lh) oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej he lu lw ln
    rw [hp u, hp w] at t
    exact t
  | false =>
    have t := lck_false (xs := xs) (q := q) (Ss := Ss) (Sw := Sw) (G := G) (Jk := Jk) (T := T) (U := U) (Wr := Wr) (Nr := Nr) (H := H) (s := s) (wh := wh) (L := L) (u := u) (w := w) (n := n) (h := h) (k := k) (ps := ps) (d := d) (lh := lh) oF oF1 oT oT1 oT2 oT3 oT4 Acc Rej he lw ln
    rw [hp w] at t
    exact reach_mono xs q Acc Rej (Inv G T Ss Sw Jk U Wr Nr H s wh u w n h) oF _ _ _
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _) t

end

end Found.Pnp2126

#print axioms Found.Pnp2126.inv_congr
#print axioms Found.Pnp2126.lt_go
#print axioms Found.Pnp2126.p_go
#print axioms Found.Pnp2126.lck_false
#print axioms Found.Pnp2126.lck_true
#print axioms Found.Pnp2126.lck_dec

/-
  T330 piece 304. found/Pnp304 -- the pin values of the start row as a table (route W, step W4c (2)).

  The start row of the succinct tableau is the layout of the shifted start configuration: cell j,
  bit b of cellK M (j == 1) q (leftC (startT R (inpR x)) j). Its value depends on j and x only
  through five bits fp x j = [j = 0, j = 1, j = 2, j < |x| + 2, bit |x| - (j - 1) of x] (pin_formula):
  pinB m R q p b is a fixed function of the pattern p and b. So the pins are a table lookup on a
  five-bit pattern computed from x and j.
    * ltB, subT, fp, trkV, pinB, ltB_zero_r, ltB_succ, ltB_false, ltB_self, ltB_big, subT_self,
      subT_zero, subT_lt, nthd_app_lt, nthd_app_len, has_lt, nthd_rv, pick_ext, trk_cell, pin_formula.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp303

namespace Found.Pnp304

open Found.Pnp7 (nthd leftC)
open Found.Pnp12 (sel)
open Found.Pnp43 (TMk pick cellK)
open Found.Pnp52 (rv rv_len)
open Found.Pnp58 (has dropR stB startT)
open Found.Pnp59 (inpR)

def ltB : Nat -> Nat -> Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => ltB a b

def subT : Nat -> Nat -> Nat
  | n, 0 => n
  | 0, _ + 1 => 0
  | n + 1, d + 1 => subT n d

/-- The five features of cell j of the start row. -/
def fp (x : List Bool) (j : Nat) : List Bool :=
  [Nat.beq j 0, Nat.beq j 1, Nat.beq j 2, ltB j (x.length + 2), nthd x (subT (x.length + 1) j)]

/-- Track t + 1 of the cell with pattern p. -/
def trkV (R : Nat) (p : List Bool) : Nat -> Bool
  | 0 => nthd p 2
  | m' + 1 => !nthd p 0 && (!nthd p 1 && sel (Nat.blt m' R) (Nat.beq m' 13 && nthd p 3)
      (Nat.beq (dropR m' R) 13 && (nthd p 3 && nthd p 4)))

/-- Bit b of the cell with pattern p. -/
def pinB (m R : Nat) (q p : List Bool) : Nat -> Bool
  | 0 => nthd p 1
  | 1 => nthd p 1
  | i + 2 => pick m i (fun i => nthd p 1 && nthd q i) (trkV R p)

theorem ltB_zero_r : forall a, ltB a 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem ltB_succ : forall d n, ltB d n = true -> ltB d (n + 1) = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | d + 1, n + 1, h => ltB_succ d n h

theorem ltB_false : forall d n, ltB d n = false -> Exists fun e => d = n + e
  | d, 0, _ => Exists.intro d (Nat.zero_add d).symm
  | 0, _ + 1, h => nomatch h
  | d + 1, n + 1, h => match ltB_false d n h with
    | Exists.intro e he => Exists.intro e (by rw [he, Nat.succ_add])

theorem ltB_self : forall n, ltB n (n + 1) = true
  | 0 => rfl
  | n + 1 => ltB_self n

theorem ltB_big : forall n e, ltB (n + (e + 1)) (n + 1) = false
  | 0, e => by rw [Nat.zero_add]; exact ltB_zero_r e
  | n + 1, e => by rw [Nat.succ_add]; exact ltB_big n e

theorem subT_self : forall n, subT n n = 0
  | 0 => rfl
  | n + 1 => subT_self n

theorem subT_zero : forall n, subT n 0 = n
  | 0 => rfl
  | _ + 1 => rfl

theorem subT_lt : forall n d, ltB d n = true -> subT n d = subT n (d + 1) + 1
  | 0, d, h => by rw [ltB_zero_r] at h; exact nomatch h
  | n + 1, 0, _ => by
    show n + 1 = subT n 0 + 1
    rw [subT_zero]
  | n + 1, d + 1, h => subT_lt n d h

theorem nthd_app_lt : forall (A B : List Bool) (d : Nat), ltB d A.length = true -> nthd (A ++ B) d = nthd A d
  | [], _, d, h => nomatch ((ltB_zero_r d).symm.trans h)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, d + 1, h => nthd_app_lt A B d h

theorem nthd_app_len : forall (A B : List Bool) (e : Nat), nthd (A ++ B) (A.length + e) = nthd B e
  | [], B, e => by
    show nthd B (0 + e) = nthd B e
    rw [Nat.zero_add]
  | _ :: A, B, e => by
    show nthd (_ :: (A ++ B)) (A.length + 1 + e) = nthd B e
    rw [Nat.succ_add]
    exact nthd_app_len A B e

theorem has_lt : forall (l : List Bool) (d : Nat), has l d = ltB d l.length
  | [], d => (ltB_zero_r d).symm
  | _ :: _, 0 => rfl
  | _ :: l, d + 1 => has_lt l d

theorem nthd_rv : forall (x : List Bool) (d : Nat), nthd (rv x) d = (ltB d x.length && nthd x (subT x.length (d + 1)))
  | [], d => by
    show false = (ltB d 0 && _)
    rw [ltB_zero_r]
    rfl
  | b :: l, d => by
    show nthd (rv l ++ [b]) d = (ltB d (l.length + 1) && nthd (b :: l) (subT l.length d))
    cases hd : ltB d l.length with
    | true =>
      rw [nthd_app_lt (rv l) [b] d (by rw [rv_len]; exact hd), nthd_rv l d, hd, ltB_succ d _ hd,
        subT_lt l.length d hd]
      rfl
    | false =>
      have ⟨e, he⟩ := ltB_false d l.length hd
      rw [he]
      have hl : l.length = (rv l).length := (rv_len l).symm
      cases e with
      | zero =>
        rw [Nat.add_zero, ltB_self, subT_self]
        have h0 := nthd_app_len (rv l) [b] 0
        rw [Nat.add_zero, <- hl] at h0
        rw [h0]
        rfl
      | succ e' =>
        rw [ltB_big]
        have h0 := nthd_app_len (rv l) [b] (e' + 1)
        rw [<- hl] at h0
        rw [h0]
        rfl

theorem pick_ext : forall (m i : Nat) (f g f' g' : Nat -> Bool), (forall i, f i = f' i) -> (forall i, g i = g' i) ->
    pick m i f g = pick m i f' g'
  | 0, i, _, _, _, _, _, hg => hg i
  | _ + 1, 0, _, _, _, _, hf, _ => hf 0
  | m + 1, i + 1, f, g, f', g', hf, hg => pick_ext m i (fun j => f (j + 1)) g (fun j => f' (j + 1)) g'
      (fun j => hf (j + 1)) hg

theorem trk_cell (R : Nat) (x : List Bool) : forall (j t : Nat),
    leftC (startT R (inpR x)) j (t + 1) = trkV R (fp x j) t
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | 1, 0 => rfl
  | 1, _ + 1 => rfl
  | d + 2, 0 => rfl
  | d + 2, m' + 1 => by
    show sel (Nat.blt m' R) (has (rv (inpR x m')) d) (nthd (rv (inpR x (dropR m' R))) d) =
      (true && (true && sel (Nat.blt m' R) (Nat.beq m' 13 && ltB d x.length)
        (Nat.beq (dropR m' R) 13 && (ltB d x.length && nthd x (subT x.length (d + 1))))))
    have hA : has (rv (inpR x m')) d = (Nat.beq m' 13 && ltB d x.length) := by
      show has (rv (Found.Pnp20.selR (Nat.beq m' 13) x [])) d = _
      cases Nat.beq m' 13 with
      | true => show has (rv x) d = ltB d x.length; rw [has_lt, rv_len]
      | false => rfl
    have hB : nthd (rv (inpR x (dropR m' R))) d =
        (Nat.beq (dropR m' R) 13 && (ltB d x.length && nthd x (subT x.length (d + 1)))) := by
      show nthd (rv (Found.Pnp20.selR (Nat.beq (dropR m' R) 13) x [])) d = _
      cases Nat.beq (dropR m' R) 13 with
      | true => exact nthd_rv x d
      | false => rfl
    rw [hA, hB]
    rfl

/-- The start-row cell bits are the table pinB on the five features. -/
theorem pin_formula (M : TMk) (R : Nat) (q x : List Bool) (j : Nat) : forall b,
    cellK M (Nat.beq j 1) q (leftC (startT R (inpR x)) j) b = pinB M.m R q (fp x j) b
  | 0 => by
    cases j with
    | zero => rfl
    | succ j' => cases j' with
      | zero => rfl
      | succ d => rfl
  | 1 => rfl
  | i + 2 => pick_ext M.m i _ _ _ _ (fun _ => rfl) (fun t => trk_cell R x j t)

end Found.Pnp304

#print axioms Found.Pnp304.ltB_zero_r
#print axioms Found.Pnp304.ltB_succ
#print axioms Found.Pnp304.ltB_false
#print axioms Found.Pnp304.ltB_self
#print axioms Found.Pnp304.ltB_big
#print axioms Found.Pnp304.subT_self
#print axioms Found.Pnp304.subT_zero
#print axioms Found.Pnp304.subT_lt
#print axioms Found.Pnp304.nthd_app_lt
#print axioms Found.Pnp304.nthd_app_len
#print axioms Found.Pnp304.has_lt
#print axioms Found.Pnp304.nthd_rv
#print axioms Found.Pnp304.pick_ext
#print axioms Found.Pnp304.trk_cell
#print axioms Found.Pnp304.pin_formula

/-
  T330 piece 2198. found/Pnp2198 -- the fields of a well-formed advice-bit input (4th cell, hNo step H10: the
  input written as a chain of pairs, and each field reader of Pnp2196 returns the field).

  encR writes a row as its length and its entries, encTb the rows one after another, encTab a table as its
  row count and its rows. encU writes the whole input: t, N, B, the two tables, i0, i1, tg, K, |A|, the
  entries of A, bs, and then the rest jb. Skipping pairs adds up (sEkT_add); a list of entries, a row and a
  table of rows of length N are skipped by |A|, |row| + 1 and |T| (N + 1) pairs. For tables with N rows of
  length N, every field reader returns its field (u_fT ... u_fjb).
    * encR, encTb, encTab, encU, sEkT_add, sEk_encL, sEk_encR, sEk_encTb, sEk_encTab, WfT, u3, u_s3, u_s4, u_at, u3_s5,
      u_fT, u_fN, u_fB, u_dD, u_uAo, u_uMo, u_rest, u_fi0, u_fi1, u_ftg, u_fK, u_fnA, u_faR, u_fbs, u_fjb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2197
import lib.Semi

namespace Found.Pnp2198

set_option autoImplicit false

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sEkT sET sET_enc sEkT_encS fldT fldT_enc0 fldT_encS)
open Found.Pnp2193 (encL)
open Found.Pnp2196

def encR (row : List Nat) (r : List Bool) : List Bool := enc (tr row.length) (encL row r)

def encTb : List (List Nat) -> List Bool -> List Bool
  | [], r => r
  | row :: T, r => encR row (encTb T r)

def encTab (T : List (List Nat)) (r : List Bool) : List Bool := enc (tr T.length) (encTb T r)

def encU (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) : List Bool :=
  enc (tr t) (enc (tr N) (enc (tr B) (encTab ta (encTab tm (enc (tr i0) (enc (tr i1) (enc tg (enc (tr K)
    (enc (tr A.length) (encL A (enc bs jb)))))))))))

theorem sEkT_add (a : Nat) : forall (b : Nat) (z : List Bool), sEkT (a + b) z = sEkT a (sEkT b z)
  | 0, _ => rfl
  | b + 1, z => sEkT_add a b (sET z)

theorem sEk_encL (k : Nat) : forall (A : List Nat) (r : List Bool), sEkT (k + A.length) (encL A r) = sEkT k r
  | [], _ => rfl
  | a :: A, r => by
    show sEkT ((k + A.length) + 1) (enc (tr a) (encL A r)) = sEkT k r
    rw [sEkT_encS]
    exact sEk_encL k A r

theorem sEk_encR (k : Nat) (row : List Nat) (r : List Bool) : sEkT (k + row.length + 1) (encR row r) = sEkT k r := by
  unfold encR
  rw [sEkT_encS]
  exact sEk_encL k row r

/-- Every row has length N. -/
def WfT (N : Nat) : List (List Nat) -> Prop
  | [] => True
  | row :: T => row.length = N /\ WfT N T

theorem sEk_encTb (N k : Nat) : forall (T : List (List Nat)) (r : List Bool), WfT N T ->
    sEkT (k + T.length * (N + 1)) (encTb T r) = sEkT k r
  | [], r, _ => by
    show sEkT (k + 0 * (N + 1)) r = sEkT k r
    rw [Nat.zero_mul]
    rfl
  | row :: T, r, h => by
    have e : k + (T.length + 1) * (N + 1) = (k + T.length * (N + 1)) + row.length + 1 := by
      rw [h.1]
      lib_nat
    show sEkT (k + (T.length + 1) * (N + 1)) (encR row (encTb T r)) = sEkT k r
    rw [e, sEk_encR]
    exact sEk_encTb N k T r h.2

theorem sEk_encTab (N : Nat) (T : List (List Nat)) (r : List Bool) (hl : T.length = N) (h : WfT N T) :
    sEkT (N * (N + 1) + 1) (encTab T r) = r := by
  unfold encTab
  rw [sEkT_encS]
  have e : N * (N + 1) = 0 + T.length * (N + 1) := by rw [hl, Nat.zero_add]
  rw [e]
  exact sEk_encTb N 0 T r h

section
variable (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
  (bs jb : List Bool)

/-- What follows the two tables. -/
def u3 : List Bool :=
  enc (tr i0) (enc (tr i1) (enc tg (enc (tr K) (enc (tr A.length) (encL A (enc bs jb))))))

theorem u_s3 : sEkT 3 (encU t N B ta tm i0 i1 tg K A bs jb) = encTab ta (encTab tm (u3 i0 i1 tg K A bs jb)) := by
  unfold encU
  rw [sEkT_encS, sEkT_encS, sEkT_encS]
  rfl

theorem u_s4 : sEkT 4 (encU t N B ta tm i0 i1 tg K A bs jb) = encTb ta (encTab tm (u3 i0 i1 tg K A bs jb)) := by
  rw [sEkT_add 1 3, u_s3]
  unfold encTab
  rw [sEkT_encS]
  rfl

theorem u_fT : fT (encU t N B ta tm i0 i1 tg K A bs jb) = t := by
  unfold fT encU
  rw [fldT_enc0, Found.Owf147.tr_len]

theorem u_fN : fN (encU t N B ta tm i0 i1 tg K A bs jb) = N := by
  unfold fN encU
  rw [fldT_encS, fldT_enc0, Found.Owf147.tr_len]

theorem u_fB : fB (encU t N B ta tm i0 i1 tg K A bs jb) = B := by
  unfold fB encU
  rw [fldT_encS, fldT_encS, fldT_enc0, Found.Owf147.tr_len]

theorem u_dD : dD (encU t N B ta tm i0 i1 tg K A bs jb) = N * (N + 1) := by
  unfold dD
  rw [u_fN]

theorem u_uAo : uAo (encU t N B ta tm i0 i1 tg K A bs jb) = encTb ta (encTab tm (u3 i0 i1 tg K A bs jb)) := u_s4 ..

theorem u_uMo (hA : ta.length = N) (hwA : WfT N ta) :
    uMo (encU t N B ta tm i0 i1 tg K A bs jb) = encTb tm (u3 i0 i1 tg K A bs jb) := by
  unfold uMo
  rw [u_dD]
  have e : 5 + N * (N + 1) = 1 + ((N * (N + 1) + 1) + 3) := by lib_nat
  rw [e, sEkT_add 1, sEkT_add (N * (N + 1) + 1) 3, u_s3, sEk_encTab N ta _ hA hwA]
  unfold encTab
  rw [sEkT_encS]
  rfl

theorem u_rest (hA : ta.length = N) (hwA : WfT N ta) (hM : tm.length = N) (hwM : WfT N tm) (k : Nat) :
    sEkT (k + 5 + N * (N + 1) + N * (N + 1)) (encU t N B ta tm i0 i1 tg K A bs jb) = sEkT k (u3 i0 i1 tg K A bs jb) := by
  have e : k + 5 + N * (N + 1) + N * (N + 1) = k + ((N * (N + 1) + 1) + ((N * (N + 1) + 1) + 3)) := by lib_nat
  rw [e, sEkT_add k, sEkT_add (N * (N + 1) + 1) (N * (N + 1) + 1 + 3), sEkT_add (N * (N + 1) + 1) 3, u_s3,
    sEk_encTab N ta _ hA hwA, sEk_encTab N tm _ hM hwM]


theorem u_at (hA : ta.length = N) (hwA : WfT N ta) (hM : tm.length = N) (hwM : WfT N tm) (c : Nat) :
    sEkT (c + 5 + dD (encU t N B ta tm i0 i1 tg K A bs jb) + dD (encU t N B ta tm i0 i1 tg K A bs jb))
      (encU t N B ta tm i0 i1 tg K A bs jb) = sEkT c (u3 i0 i1 tg K A bs jb) := by
  rw [u_dD]
  exact u_rest t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM c

theorem u3_s5 : sEkT 5 (u3 i0 i1 tg K A bs jb) = encL A (enc bs jb) := by
  unfold u3
  rw [sEkT_encS, sEkT_encS, sEkT_encS, sEkT_encS, sEkT_encS]
  rfl

variable (hA : ta.length = N) (hwA : WfT N ta) (hM : tm.length = N) (hwM : WfT N tm)
include hA hwA hM hwM

theorem u_fi0 : fi0 (encU t N B ta tm i0 i1 tg K A bs jb) = i0 := by
  unfold fi0
  have e := u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM 0
  rw [Nat.zero_add] at e
  rw [e]
  show (fET (enc (tr i0) _)).length = i0
  rw [fET_enc, Found.Owf147.tr_len]

theorem u_fi1 : fi1 (encU t N B ta tm i0 i1 tg K A bs jb) = i1 := by
  unfold fi1
  have e := u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM 1
  have e1 : 1 + 5 = 6 := rfl
  rw [e1] at e
  rw [e]
  unfold u3
  rw [sEkT_encS]
  show (fET (enc (tr i1) _)).length = i1
  rw [fET_enc, Found.Owf147.tr_len]

theorem u_ftg : ftg (encU t N B ta tm i0 i1 tg K A bs jb) = tg := by
  unfold ftg
  have e := u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM 2
  have e1 : 2 + 5 = 7 := rfl
  rw [e1] at e
  rw [e]
  unfold u3
  rw [sEkT_encS, sEkT_encS]
  show fET (enc tg _) = tg
  rw [fET_enc]

theorem u_fK : fK (encU t N B ta tm i0 i1 tg K A bs jb) = K := by
  unfold fK
  have e := u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM 3
  have e1 : 3 + 5 = 8 := rfl
  rw [e1] at e
  rw [e]
  unfold u3
  rw [sEkT_encS, sEkT_encS, sEkT_encS]
  show (fET (enc (tr K) _)).length = K
  rw [fET_enc, Found.Owf147.tr_len]

theorem u_fnA : fnA (encU t N B ta tm i0 i1 tg K A bs jb) = A.length := by
  unfold fnA
  have e := u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM 4
  have e1 : 4 + 5 = 9 := rfl
  rw [e1] at e
  rw [e]
  unfold u3
  rw [sEkT_encS, sEkT_encS, sEkT_encS, sEkT_encS]
  show (fET (enc (tr A.length) _)).length = A.length
  rw [fET_enc, Found.Owf147.tr_len]

theorem u_faR : faR (encU t N B ta tm i0 i1 tg K A bs jb) = encL A (enc bs jb) := by
  unfold faR
  have e := u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM 5
  have e1 : 5 + 5 = 10 := rfl
  rw [e1] at e
  rw [e, u3_s5]

theorem u_fbs : fbs (encU t N B ta tm i0 i1 tg K A bs jb) = bs := by
  unfold fbs
  rw [u_fnA t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM]
  have e2 : 10 + dD (encU t N B ta tm i0 i1 tg K A bs jb) + dD (encU t N B ta tm i0 i1 tg K A bs jb) + A.length =
      (0 + A.length + 5) + 5 + dD (encU t N B ta tm i0 i1 tg K A bs jb) + dD (encU t N B ta tm i0 i1 tg K A bs jb) := by
    lib_nat
  rw [e2, u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM, sEkT_add _ 5, u3_s5, sEk_encL 0 A]
  show fET (enc bs jb) = bs
  rw [fET_enc]

theorem u_fjb : fjb (encU t N B ta tm i0 i1 tg K A bs jb) = jb := by
  unfold fjb
  rw [u_fnA t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM]
  have e2 : 11 + dD (encU t N B ta tm i0 i1 tg K A bs jb) + dD (encU t N B ta tm i0 i1 tg K A bs jb) + A.length =
      ((1 + A.length) + 5) + 5 + dD (encU t N B ta tm i0 i1 tg K A bs jb) + dD (encU t N B ta tm i0 i1 tg K A bs jb) := by
    lib_nat
  rw [e2, u_at t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM, sEkT_add _ 5, u3_s5, sEk_encL 1 A]
  show sET (enc bs jb) = jb
  rw [sET_enc]

end

end Found.Pnp2198
#print axioms Found.Pnp2198.encR
#print axioms Found.Pnp2198.encTb
#print axioms Found.Pnp2198.encTab
#print axioms Found.Pnp2198.encU
#print axioms Found.Pnp2198.sEkT_add
#print axioms Found.Pnp2198.sEk_encL
#print axioms Found.Pnp2198.sEk_encR
#print axioms Found.Pnp2198.WfT
#print axioms Found.Pnp2198.sEk_encTb
#print axioms Found.Pnp2198.sEk_encTab
#print axioms Found.Pnp2198.u3
#print axioms Found.Pnp2198.u_s3
#print axioms Found.Pnp2198.u_s4
#print axioms Found.Pnp2198.u_fT
#print axioms Found.Pnp2198.u_fN
#print axioms Found.Pnp2198.u_fB
#print axioms Found.Pnp2198.u_dD
#print axioms Found.Pnp2198.u_uAo
#print axioms Found.Pnp2198.u_uMo
#print axioms Found.Pnp2198.u_rest
#print axioms Found.Pnp2198.u_at
#print axioms Found.Pnp2198.u3_s5
#print axioms Found.Pnp2198.u_fi0
#print axioms Found.Pnp2198.u_fi1
#print axioms Found.Pnp2198.u_ftg
#print axioms Found.Pnp2198.u_fK
#print axioms Found.Pnp2198.u_fnA
#print axioms Found.Pnp2198.u_faR
#print axioms Found.Pnp2198.u_fbs
#print axioms Found.Pnp2198.u_fjb

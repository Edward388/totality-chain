/-
  T330 piece 2123. found/Pnp2123 -- comparing two registers and keeping them (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): the last-toucher test compares the numbers u, w' and j + 1 and
  high chunks, and each is used more than once, so the comparison must keep its operands. LtCpAt copies
  A onto T1 and B onto T2 (CopyAt, Pnp1294, temporary t) and compares T1 with T2 from the equal state
  (CmpGAt, Pnp1442), going to Y when the first is smaller and to Nn otherwise. lt_run: the run ends at
  tB (ltB (binV a) (binV b)) Y Nn with A, B kept, T1, T2, t empty and every other register kept, within
  9 (|a| + |b|) + 6 steps.

  tB, tgt_ne0, LtCpAt, lt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1442
import found.Pnp2098
import found.Pnp2092

namespace Found.Pnp2123

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt copy_run)
open Found.Pnp1314 (cmpL tgt)
open Found.Pnp1442 (CmpGAt cmp_runG)
open Found.Pnp2098 (ltB ltB_t ltB_of)

/-- The exit chosen by a Bool. -/
def tB (b : Bool) (Y Nn : Nat) : Nat :=
  match b with
  | true => Y
  | false => Nn

theorem tgt_ne0 (Y Nn : Nat) : forall s : Nat, Not (s = 0) -> tgt Y Nn Nn s = Nn
  | 0, h => absurd rfl h
  | 1, _ => rfl
  | _ + 2, _ => rfl

structure LtCpAt (q : List IIns) (o A B T1 T2 t Y Nn : Nat) : Prop where
  c1 : CopyAt q o A T1 t (o + 12)
  c2 : CopyAt q (o + 12) B T2 t (o + 28)
  cm : CmpGAt q (o + 24) T1 T2 Y Nn Nn

theorem e9 (a b : Nat) : 7 * a + 2 + (7 * b + 2 + (2 * (a + b) + 2)) = 9 * (a + b) + 6 := by lib_nat

theorem lt_run (xs : List (List Bool)) (q : List IIns) (o A B T1 T2 t Y Nn : Nat) (he : LtCpAt q o A B T1 T2 t Y Nn)
    (hAB : Nat.beq A B = false) (hA1 : Nat.beq A T1 = false) (hA2 : Nat.beq A T2 = false) (hAt : Nat.beq A t = false)
    (hB1 : Nat.beq B T1 = false) (hB2 : Nat.beq B T2 = false) (hBt : Nat.beq B t = false)
    (h12 : Nat.beq T1 T2 = false) (h1t : Nat.beq T1 t = false) (h2t : Nat.beq T2 t = false)
    (a b : List Bool) (x : Nat -> List Bool) (ha : x A = a) (hb : x B = b) (h1 : x T1 = []) (h2 : x T2 = []) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 9 * (a.length + b.length) + 6 /\
      IRuns xs q N o x (tB (ltB (binV a) (binV b)) Y Nn) y /\ y A = a /\ y B = b /\ y T1 = [] /\ y T2 = [] /\ y t = [] /\
      (forall i, Nat.beq i A = false -> Nat.beq i B = false -> Nat.beq i T1 = false -> Nat.beq i T2 = false ->
        Nat.beq i t = false -> y i = x i) := by
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o A T1 t (o + 12) he.c1 hAt h1t hA1 (hcd' _ _ hA1) (hcd' _ _ hAt)
    a [] x ha h1 ht
  rw [Found.Pnp1294.app_nil2] at c1
  have yB : y1 B = b := by rw [k1 B (hcd' _ _ hAB) hB1 hBt]; exact hb
  have y2' : y1 T2 = [] := by rw [k1 T2 (hcd' _ _ hA2) (hcd' _ _ h12) h2t]; exact h2
  obtain ⟨N2, y2, b2, R2, a2, c2, t2, k2⟩ := copy_run xs q (o + 12) B T2 t (o + 28) he.c2 hBt h2t hB2 (hcd' _ _ hB2) (hcd' _ _ hBt)
    b [] y1 yB y2' t1
  rw [Found.Pnp1294.app_nil2] at c2
  have y2T1 : y2 T1 = a := by rw [k2 T1 (hcd' _ _ hB1) h12 h1t]; exact c1
  obtain ⟨N3, y3, b3, R3, z1, z2, k3⟩ := cmp_runG xs q (o + 24) Y Nn Nn T1 T2 h12 (hcd' _ _ h12) he.cm a b y2 y2T1 c2
  have tg : tgt Y Nn Nn (cmpL a b 1) = tB (ltB (binV a) (binV b)) Y Nn := by
    cases Found.Pnp2092.lt_or_ge' (binV a) (binV b) with
    | inl h => rw [Found.Pnp1315.cmpB_lt a b h, ltB_of h]; rfl
    | inr h =>
      rw [tgt_ne0 Y Nn _ (Found.Pnp1315.cmpB_ge a b h)]
      cases c : ltB (binV a) (binV b) with
      | false => rfl
      | true => exact absurd (ltB_t c) (Nat.not_lt_of_le h)
  rw [tg] at R3
  refine ⟨N1 + (N2 + N3), y3, ?_, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 N3 _ _ _ _ _ _ R2 R3), ?_, ?_, z1, z2, ?_, ?_⟩
  · rw [<- e9]
    exact Nat.add_le_add b1 (Nat.add_le_add b2 b3)
  · rw [k3 A hA1 hA2, k2 A hAB hA2 hAt]; exact a1
  · rw [k3 B hB1 hB2]; exact a2
  · rw [k3 t (hcd' _ _ h1t) (hcd' _ _ h2t)]; exact t2
  · intro i a b c d f
    rw [k3 i c d, k2 i b d f, k1 i a c f]

end Found.Pnp2123

#print axioms Found.Pnp2123.tgt_ne0
#print axioms Found.Pnp2123.e9
#print axioms Found.Pnp2123.lt_run

/-
  T330 piece 2117. found/Pnp2117 -- reading the four numbers of a last-toucher test (route (a)-2, concrete
  checker H10 step (v), part (E6) F2b): four number gadgets DecBAt (Pnp2114) in a row, each ending where
  the next starts (Lck4At), read from string k2 the four numbers j, r, e, w' of a last-toucher test name
  (dZ2, Pnp2115) into four empty registers, high bit first, so each register holds its number as binV
  (lck4_run). p ends past the numbers, t stays empty and every other register is kept, within
  4 (B + 1) (12 B + 30) steps when |p| + |z| <= B.

  dec_step, Lck4At, lck4_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2115
import found.Pnp2116

namespace Found.Pnp2117

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1289 (Keep4)
open Found.Pnp2109 (decB getN)
open Found.Pnp2114 (DecBAt Pos revOnto decb_run)
open Found.Pnp2115 (vR decNs2)

/-- One number into an empty register. -/
theorem dec_step (xs : List (List Bool)) (q : List IIns) (o k2 p d t E : Nat) (he : DecBAt q o k2 p d t E)
    (hpt : Nat.beq p t = false) (hdp : Nat.beq d p = false) (hdt : Nat.beq d t = false)
    (hpd : Nat.beq p d = false) (htd : Nat.beq t d = false) (B : Nat) (z : List Bool) (x : Nat -> List Bool)
    (l : List Bool) (hp : x p = l) (ht : x t = []) (hd : x d = []) (hP : Pos xs k2 (binV l) z)
    (hB : l.length + z.length <= B) :
    Exists fun N => Exists fun y => Exists fun l' : List Bool => N <= (B + 1) * (12 * B + 30) /\
      IRuns xs q N o x E y /\ y p = l' /\ Pos xs k2 (binV l') (decB z).2 /\ l'.length + (decB z).2.length <= B /\
      y t = [] /\ binV (y d) = vR (decB z).1 /\ Keep4 p t d d x y := by
  obtain ⟨N, y, l', hN, R, yp, P', L', yt, yd, yk⟩ := decb_run xs q o k2 p d t E he hpt hdp hdt hpd htd B z x l [] hp ht hd hP hB
  have hz : z.length + 1 <= B + 1 := Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hB) 1
  refine ⟨N, y, l', Nat.le_trans hN (Nat.mul_le_mul_right _ hz), R, yp, P', L', yt, ?_, yk⟩
  rw [yd]
  rfl

structure Lck4At (q : List IIns) (o k2 p t dj dr de dw E : Nat) : Prop where
  g1 : DecBAt q o k2 p dj t (o + 28)
  g2 : DecBAt q (o + 28) k2 p dr t (o + 56)
  g3 : DecBAt q (o + 56) k2 p de t (o + 84)
  g4 : DecBAt q (o + 84) k2 p dw t E

theorem e4 (C : Nat) : C + (C + (C + C)) = 4 * C := by lib_nat

theorem lck4_run (xs : List (List Bool)) (q : List IIns) (o k2 p t dj dr de dw E : Nat) (he : Lck4At q o k2 p t dj dr de dw E)
    (hpt : Nat.beq p t = false)
    (h1p : Nat.beq dj p = false) (h1t : Nat.beq dj t = false) (hp1 : Nat.beq p dj = false) (ht1 : Nat.beq t dj = false)
    (h2p : Nat.beq dr p = false) (h2t : Nat.beq dr t = false) (hp2 : Nat.beq p dr = false) (ht2 : Nat.beq t dr = false)
    (h3p : Nat.beq de p = false) (h3t : Nat.beq de t = false) (hp3 : Nat.beq p de = false) (ht3 : Nat.beq t de = false)
    (h4p : Nat.beq dw p = false) (h4t : Nat.beq dw t = false) (hp4 : Nat.beq p dw = false) (ht4 : Nat.beq t dw = false)
    (h12 : Nat.beq dj dr = false) (h13 : Nat.beq dj de = false) (h14 : Nat.beq dj dw = false)
    (h23 : Nat.beq dr de = false) (h24 : Nat.beq dr dw = false) (h34 : Nat.beq de dw = false)
    (B : Nat) (z : List Bool) (x : Nat -> List Bool) (l : List Bool) (hp : x p = l) (ht : x t = [])
    (hj : x dj = []) (hr : x dr = []) (hE : x de = []) (hw : x dw = []) (hP : Pos xs k2 (binV l) z)
    (hB : l.length + z.length <= B) :
    Exists fun N => Exists fun y => N <= 4 * ((B + 1) * (12 * B + 30)) /\ IRuns xs q N o x E y /\
      binV (y dj) = getN (decNs2 4 z).1 0 /\ binV (y dr) = getN (decNs2 4 z).1 1 /\
      binV (y de) = getN (decNs2 4 z).1 2 /\ binV (y dw) = getN (decNs2 4 z).1 3 /\ y t = [] /\
      (forall i, Nat.beq i p = false -> Nat.beq i t = false -> Nat.beq i dj = false -> Nat.beq i dr = false ->
        Nat.beq i de = false -> Nat.beq i dw = false -> y i = x i) := by
  obtain ⟨N1, y1, l1, n1, R1, p1, P1, L1, t1, d1, k1⟩ := dec_step xs q o k2 p dj t _ he.g1 hpt h1p h1t hp1 ht1 B z x l hp ht hj hP hB
  have y1r : y1 dr = [] := by rw [k1 dr h2p h2t (Found.Pnp1289.hcd' dr dj h12) (Found.Pnp1289.hcd' dr dj h12)]; exact hr
  have y1e : y1 de = [] := by rw [k1 de h3p h3t (Found.Pnp1289.hcd' de dj h13) (Found.Pnp1289.hcd' de dj h13)]; exact hE
  have y1w : y1 dw = [] := by rw [k1 dw h4p h4t (Found.Pnp1289.hcd' dw dj h14) (Found.Pnp1289.hcd' dw dj h14)]; exact hw
  obtain ⟨N2, y2, l2, n2, R2, p2, P2, L2, t2, d2, k2'⟩ := dec_step xs q (o + 28) k2 p dr t _ he.g2 hpt h2p h2t hp2 ht2 B _ y1 l1 p1 t1 y1r P1 L1
  have y2e : y2 de = [] := by rw [k2' de h3p h3t (Found.Pnp1289.hcd' de dr h23) (Found.Pnp1289.hcd' de dr h23)]; exact y1e
  have y2w : y2 dw = [] := by rw [k2' dw h4p h4t (Found.Pnp1289.hcd' dw dr h24) (Found.Pnp1289.hcd' dw dr h24)]; exact y1w
  obtain ⟨N3, y3, l3, n3, R3, p3, P3, L3, t3, d3, k3⟩ := dec_step xs q (o + 56) k2 p de t _ he.g3 hpt h3p h3t hp3 ht3 B _ y2 l2 p2 t2 y2e P2 L2
  have y3w : y3 dw = [] := by rw [k3 dw h4p h4t (Found.Pnp1289.hcd' dw de h34) (Found.Pnp1289.hcd' dw de h34)]; exact y2w
  obtain ⟨N4, y4, l4, n4, R4, p4, P4, L4, t4, d4, k4⟩ := dec_step xs q (o + 84) k2 p dw t _ he.g4 hpt h4p h4t hp4 ht4 B _ y3 l3 p3 t3 y3w P3 L3
  refine ⟨N1 + (N2 + (N3 + N4)), y4, ?_, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2
    (iruns_seq xs q N3 N4 _ _ _ _ _ _ R3 R4)), ?_, ?_, ?_, d4, t4, ?_⟩
  · rw [<- e4]
    exact Nat.add_le_add n1 (Nat.add_le_add n2 (Nat.add_le_add n3 n4))
  · rw [k4 dj h1p h1t h14 h14, k3 dj h1p h1t h13 h13, k2' dj h1p h1t h12 h12]; exact d1
  · rw [k4 dr h2p h2t h24 h24, k3 dr h2p h2t h23 h23]; exact d2
  · rw [k4 de h3p h3t h34 h34]; exact d3
  · intro i a b c d e f
    rw [k4 i a b f f, k3 i a b e e, k2' i a b d d, k1 i a b c c]

end Found.Pnp2117

#print axioms Found.Pnp2117.dec_step
#print axioms Found.Pnp2117.e4
#print axioms Found.Pnp2117.lck4_run

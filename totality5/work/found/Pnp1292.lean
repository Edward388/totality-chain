/-
  T330 piece 1292. found/Pnp1292 -- reading slot j of a table (route (a)-2, step (viii), part (b2),
  PNP_MAP note 91 progress 38: the gadget SlotAt q o k j W W2 p t c d is AdvAt at o followed by RdAt
  at o + 15. With p at the binary position l of the table base, J ones in j, the slot width w in W
  and v ones in c, it moves p to slot J (binV l + J w) and pushes the v bits stored there onto d,
  ending at o + 28 with d = rdS (binV l + J w) v ++ acc, p at binV l + J w + v, j, c, W2, t empty
  and W restored, in at most J (w (6 B + 6) + 3 w + 4) + v (6 B + 8) + 2 steps for any
  B >= |l| + J w + v (slot_run); registers outside j, W, W2, p, t, c, d are kept).

  SlotAt, Keep7; e_tot, e_lenB, e15, slot_run.
    * SlotAt; slot_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1291

namespace Found.Pnp1292

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (RdAt rd_run)
open Found.Pnp1290 (AdvAt adv_run)
open Found.Pnp1291 (rdS rdL_rdS)

structure SlotAt (q : List IIns) (o k j W W2 p t c d : Nat) : Prop where
  adv : AdvAt q o j W W2 p t
  rd : RdAt q (o + 15) k p d c t

/-- Registers other than the seven used are kept. -/
def Keep7 (a b c d e f g : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i c = false -> Nat.beq i d = false ->
    Nat.beq i e = false -> Nat.beq i f = false -> Nat.beq i g = false -> y i = x i

theorem e_tot (A V N1 N2 : Nat) (h1 : N1 <= A + 1) (h2 : N2 <= V + 1) : N1 + N2 <= A + V + 2 := by
  have e : A + V + 2 = (A + 1) + (V + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add h1 h2

theorem e_lenB (L M v : Nat) : L + M + v = L + (M + v) := Nat.add_assoc L M v

theorem e15 (o : Nat) : o + 15 + 13 = o + 28 := rfl

theorem slot_run (xs : List (List Bool)) (q : List IIns) (o k j W W2 p t c d : Nat) (he : SlotAt q o k j W W2 p t c d)
    (hpt : Nat.beq p t = false) (hW2W : Nat.beq W2 W = false) (hpW : Nat.beq p W = false) (htW : Nat.beq t W = false)
    (hjW : Nat.beq j W = false) (hpW2 : Nat.beq p W2 = false) (htW2 : Nat.beq t W2 = false)
    (hjW2 : Nat.beq j W2 = false) (hWp : Nat.beq W p = false) (hWt : Nat.beq W t = false)
    (hW2p : Nat.beq W2 p = false) (hW2t : Nat.beq W2 t = false) (hWW2 : Nat.beq W W2 = false)
    (hjp : Nat.beq j p = false) (hjt : Nat.beq j t = false) (hWj : Nat.beq W j = false) (hW2j : Nat.beq W2 j = false)
    (hpj : Nat.beq p j = false) (htj : Nat.beq t j = false)
    (hdp : Nat.beq d p = false) (hdt : Nat.beq d t = false) (hdc : Nat.beq d c = false) (hpc : Nat.beq p c = false)
    (htc : Nat.beq t c = false) (htd : Nat.beq t d = false) (hpd : Nat.beq p d = false) (hcp : Nat.beq c p = false)
    (hct : Nat.beq c t = false)
    (hcj : Nat.beq c j = false) (hcW : Nat.beq c W = false) (hcW2 : Nat.beq c W2 = false)
    (hdj : Nat.beq d j = false) (hdW : Nat.beq d W = false) (hdW2 : Nat.beq d W2 = false)
    (hWc : Nat.beq W c = false) (hWd : Nat.beq W d = false) (hjc : Nat.beq j c = false) (hjd : Nat.beq j d = false)
    (hW2c : Nat.beq W2 c = false) (hW2d : Nat.beq W2 d = false)
    (w B J v : Nat) (x : Nat -> List Bool) (l acc : List Bool) (hj : x j = onesL J) (hW : x W = onesL w)
    (hW2 : x W2 = []) (hp : x p = l) (ht : x t = []) (hc : x c = onesL v) (hd : x d = acc)
    (hB : l.length + J * w + v <= B) :
    Exists fun N => Exists fun y => N <= J * (w * (6 * B + 6) + w * 3 + 4) + v * (6 * B + 8) + 2 /\
      IRuns xs q N o x (o + 28) y /\ y j = [] /\ y W = onesL w /\ y W2 = [] /\ y c = [] /\ y t = [] /\
      binV (y p) = binV l + J * w + v /\ y d = rdS xs k (binV l + J * w) v ++ acc /\ Keep7 j W W2 p t c d x y := by
  have hB1 : l.length + J * w <= B := Nat.le_trans (Nat.le_add_right _ v) hB
  obtain ⟨N1, y1, h1, R1, j1, W1, W21, p1, l1, t1, k1⟩ :=
    adv_run xs q o j W W2 p t he.adv hpt hW2W hpW htW hjW hpW2 htW2 hjW2 hWp hWt hW2p hW2t hWW2 hjp hjt hWj hW2j hpj htj
      w B J x l hj hW hW2 hp ht hB1
  have c1 : y1 c = onesL v := by rw [k1 c hcj hcW hcW2 hcp hct]; exact hc
  have d1 : y1 d = acc := by rw [k1 d hdj hdW hdW2 hdp hdt]; exact hd
  have hB2 : (y1 p).length + v <= B :=
    Nat.le_trans (Nat.add_le_add_right l1 v) hB
  obtain ⟨N2, y, h2, R2, c2, p2, _, t2, d2, k2⟩ :=
    rd_run xs q (o + 15) k p d c t he.rd hpt hdp hdt hdc hpc htc htd hpd hcp hct B v y1 (y1 p) acc c1 rfl t1 d1 hB2
  rw [e15] at R2
  refine ⟨N1 + N2, y, e_tot _ _ N1 N2 h1 h2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2,
    by rw [k2 j hjc hjp hjt hjd]; exact j1, by rw [k2 W hWc hWp hWt hWd]; exact W1,
    by rw [k2 W2 hW2c hW2p hW2t hW2d]; exact W21, c2, t2, by rw [p2, p1], ?_, ?_⟩
  · rw [d2, rdL_rdS, p1]
  · intro i a b e f g h m
    rw [k2 i h f g m, k1 i a b e f g]

end Found.Pnp1292

#print axioms Found.Pnp1292.e_tot
#print axioms Found.Pnp1292.e_lenB
#print axioms Found.Pnp1292.e15
#print axioms Found.Pnp1292.slot_run

/-
  T330 piece 1334. found/Pnp1334 -- reading a field in amortized constant time per bit (route (a)-2,
  step (viii), PNP_MAP note 91 progress 46, part (c2): the field reader RdAt (Pnp1289) moves its
  binary position by one per bit, and rd_run bounds each move by the length of the position, a log
  factor per bit. With the potential 6 ones of the position (Pnp819) the cost of w bits is linear:
  rd_runP gives N + 6 ones (y p) <= 14 w + 1 + 6 ones l, so reading the whole witness in order costs
  a constant per bit plus one potential, which is what the checker's time bound needs).

  e_pot, e0, rd_runP.
    * rd_runP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1333
import found.Pnp819

namespace Found.Pnp1334

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil)
open Found.Pnp779 (onesL lead incL binV_inc)
open Found.Pnp819 (ones ones_inc)
open Found.Pnp1289 (RdAt rdL Keep4 rd_one)

theorem e_pot (N1 N2 K L w I J : Nat) (h1 : N1 <= 6 * L + 8) (hI : I + L = J + 1)
    (h2 : N2 + 6 * K <= 14 * w + 1 + 6 * I) : N1 + N2 + 6 * K <= 14 * (w + 1) + 1 + 6 * J := by
  have e : N1 + N2 + 6 * K = N1 + (N2 + 6 * K) := by lib_nat
  have f : 6 * L + 8 + (14 * w + 1 + 6 * I) = 14 * w + 9 + 6 * (I + L) := by lib_nat
  have g : 14 * w + 9 + 6 * (J + 1) = 14 * (w + 1) + 1 + 6 * J := by lib_nat
  rw [e, <- g, <- hI, <- f]
  exact Nat.add_le_add h1 h2

theorem e0 (J : Nat) : 1 + 6 * J = 14 * 0 + 1 + 6 * J := by lib_nat

/-- Reading w bits with the potential 6 ones of the position. -/
theorem rd_runP (xs : List (List Bool)) (q : List IIns) (o k p d c t : Nat) (he : RdAt q o k p d c t)
    (hpt : Nat.beq p t = false) (hdp : Nat.beq d p = false) (hdt : Nat.beq d t = false)
    (hdc : Nat.beq d c = false) (hpc : Nat.beq p c = false) (htc : Nat.beq t c = false) (htd : Nat.beq t d = false)
    (hpd : Nat.beq p d = false) (hcp : Nat.beq c p = false) (hct : Nat.beq c t = false) :
    forall (w : Nat) (x : Nat -> List Bool) (l acc : List Bool), x c = onesL w -> x p = l -> x t = [] -> x d = acc ->
      Exists fun N => Exists fun y => N + 6 * ones (y p) <= 14 * w + 1 + 6 * ones l /\ IRuns xs q N o x (o + 13) y /\
        y c = [] /\ binV (y p) = binV l + w /\ y t = [] /\ y d = rdL xs k (binV l) w acc /\ Keep4 c p t d x y /\
        (y p).length <= l.length + w
  | 0, x, l, acc, hc, hp, ht, hd => by
    refine ⟨1, x, ?_, irun1_pop_nil xs q o c (o + 13) (o + 1) (o + 1) he.i0 x hc, hc,
      by rw [hp]; rfl, ht, hd, fun _ _ _ _ _ => rfl, by rw [hp]; exact Nat.le_refl _⟩
    rw [hp]; exact Nat.le_of_eq (e0 (ones l))
  | w + 1, x, l, acc, hc, hp, ht, hd => by
    obtain ⟨N1, y1, h1, R1, c1, p1, t1, d1, k1⟩ :=
      rd_one xs q o k p d c t he hpt hdp hdt hdc hpc htc htd hpd hcp hct x (onesL w) l acc hc hp ht hd
    obtain ⟨N2, y, h2, R2, c2, p2, t2, d2, k2, l2⟩ :=
      rd_runP xs q o k p d c t he hpt hdp hdt hdc hpc htc htd hpd hcp hct w y1 (incL l) _ c1 p1 t1 d1
    refine ⟨N1 + N2, y, e_pot N1 N2 _ (lead l) w (ones (incL l)) (ones l) h1 (ones_inc l) h2,
      iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, c2, ?_, t2, ?_, ?_, ?_⟩
    · rw [p2, binV_inc, Found.Pnp1289.e_pos]
    · rw [d2, binV_inc]; rfl
    · intro i a b e f
      rw [k2 i a b e f, k1 i a b e f]
    · exact Nat.le_trans l2 (Nat.le_trans (Nat.add_le_add_right (Found.Pnp804.len_incL l) w)
        (Nat.le_of_eq (Found.Pnp1289.e_len _ w)))

end Found.Pnp1334

#print axioms Found.Pnp1334.e_pot
#print axioms Found.Pnp1334.e0
#print axioms Found.Pnp1334.rd_runP

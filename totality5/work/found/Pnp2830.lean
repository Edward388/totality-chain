/-
  T330 piece 2830. found/Pnp2830 -- H67 path (i), piece K6f-23f6b: the counter circuits cut to the used range, and
  the size of the rounds.
  The P/poly counter circuits of cf_fun (Pnp2814) are only constrained at m < M and question length qd < QB0. clipC
  keeps them there and puts the empty circuit elsewhere, so after fixO (Pnp2822) every counter circuit has size at most
  SC when SC bounds the P/poly size plus one (clipC_size), and it still meets the counter spec in the used range
  (clipC_csp). With the seed sizes of Pnp2829, the round circuit built from them has the size bound of the value-wire
  rounds (rounds_sizeF, from Pnp2748.iter_sizeV and Pnp2745.thr_GV).
    * blt_of_lt, clipC_in, clipC_csp, clipC_size, rounds_sizeF.
  CIC dependence: none.
-/
import found.Pnp2829
namespace Found.Pnp2830
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC)

theorem blt_of_lt (a b : Nat) (h : a < b) : Nat.blt a b = true := by
  cases e : Nat.blt a b with
  | true => rfl
  | false => exact absurd (Nat.lt_of_lt_of_le h (Found.Pnp2822.blt_false a b e)) (Nat.lt_irrefl a)

/-- Keep the counter circuits at m < M and qd < QB, the empty circuit elsewhere. -/
def clipC (Cf : Nat -> Nat -> Prod Circ Nat) (M QB m qd : Nat) : Prod Circ Nat :=
  cond (Nat.blt m M && Nat.blt qd QB) (Cf m qd) ([], 0)

theorem clipC_in (Cf : Nat -> Nat -> Prod Circ Nat) (M QB m qd : Nat) (hm : m < M) (hq : qd < QB) :
    clipC Cf M QB m qd = Cf m qd := by
  unfold clipC
  rw [blt_of_lt m M hm, blt_of_lt qd QB hq]
  rfl

theorem clipC_csp (e : Found.Pnp3.PE) (n L l M QB : Nat) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hCf : forall m, m < M -> forall qd, qd < QB -> Found.Pnp2814.CSp e n L l m qd (Cf m qd)) :
    forall m, m < M -> forall qd, qd < QB -> Found.Pnp2814.CSp e n L l m qd (clipC Cf M QB m qd) :=
  fun m hm qd hq => by rw [clipC_in Cf M QB m qd hm hq]; exact hCf m hm qd hq

theorem clipC_size (e : Found.Pnp3.PE) (n L l M QB : Nat) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hCf : forall m, m < M -> forall qd, qd < QB -> Found.Pnp2814.CSp e n L l m qd (Cf m qd)) (SC : Nat) (h1 : 1 ≤ SC)
    (hSC : forall m qd, m < M -> qd < QB -> Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (m qd : Nat) : sizeC (Found.Pnp2822.fixO (clipC Cf M QB m qd)).1 ≤ SC := by
  cases ha : Nat.blt m M with
  | false =>
    have e1 : clipC Cf M QB m qd = ([], 0) := by unfold clipC; rw [ha]; rfl
    rw [e1]; exact Nat.le_trans (Found.Pnp2822.fixO_size _) h1
  | true =>
    cases hb : Nat.blt qd QB with
    | false =>
      have e1 : clipC Cf M QB m qd = ([], 0) := by unfold clipC; rw [ha, hb]; rfl
      rw [e1]; exact Nat.le_trans (Found.Pnp2822.fixO_size _) h1
    | true =>
      have hm := Found.Pnp2822.blt_true m M ha
      have hq := Found.Pnp2822.blt_true qd QB hb
      rw [clipC_in Cf M QB m qd hm hq]
      exact Nat.le_trans (Found.Pnp2822.fixO_size _) (Nat.le_trans (Nat.add_le_add_right (hCf m hm qd hq).1 1) (hSC m qd hm hq))

/-- **The rounds built from the cut counter circuits are small.** -/
theorem rounds_sizeF (e : Found.Pnp3.PE) (n L l M QB0 t0 hh base : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool))
    (Cf : Nat -> Nat -> Prod Circ Nat)
    (hCf : forall m, m < M -> forall qd, qd < QB0 -> Found.Pnp2814.CSp e n L l m qd (Cf m qd))
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (y1 : List Bool) (ys : List (List Bool)) (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
    (Tb QB SC : Nat) (h1 : 1 ≤ SC)
    (hSC : forall m qd, m < M -> qd < QB0 -> Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (hTb : forall m, (g m).length ≤ Tb)
    (hQB : forall m w, m < M -> w ≤ t0 -> Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤ QB)
    (C0 : Circ) :
    sizeC (Found.Pnp2743.iterC n L l f (fun m qd => Found.Pnp2822.fixO (clipC Cf M QB0 m qd)) base g hh M y1 ys t0 C0 []).1 ≤
      sizeC C0 + t0 * ((ys.length + 1) * (n + 2 + (M * (Tb * (QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) +
        (M + 1) * (3 * (M + 1)))) + ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) :=
  Found.Pnp2748.iter_sizeV n L l f (fun m qd => Found.Pnp2822.fixO (clipC Cf M QB0 m qd)) base g hh M
    (Tb * (QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) t0
    (fun W ps y m C1 hW hWb hm => Found.Pnp2745.thr_GV n L l f (fun m qd => Found.Pnp2822.fixO (clipC Cf M QB0 m qd)) W ps y g hh m C1
      t0 Tb QB SC hW hWb (hT m) (hTb m) (fun w hw => hQB m w hm hw) (clipC_size e n L l M QB0 Cf hCf SC h1 hSC m _))
    y1 ys hyk t0 C0 [] (fun _ h => nomatch h) (Nat.le_of_eq (Nat.zero_add t0))

end Found.Pnp2830

#print axioms Found.Pnp2830.blt_of_lt
#print axioms Found.Pnp2830.clipC_in
#print axioms Found.Pnp2830.clipC_csp
#print axioms Found.Pnp2830.clipC_size
#print axioms Found.Pnp2830.rounds_sizeF

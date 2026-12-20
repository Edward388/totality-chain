/-
  T330 piece 2132. found/Pnp2132 -- scanning the numbers of the test name (route (a)-2, concrete checker
  H10 step (v), part (E6) F5). ScanAt is a loop over M numbers written in string k2 from the position
  in register pp: pop the counter C (empty: exit E), read one number into X (DecBAt, Pnp2114), run a body
  that decides f on the value of X and leaves every register as it was, clear X, repeat. scan_run: from a
  counter of M ones the run ends at E when f holds for all of the first M numbers (allN) and at the body's
  other exit Out at the first number where it fails, keeping every register outside pp, C, X and the
  scratch t, within M (1 + (B + 1)(12 B + 30) + Kb + (B + 1)) + 1 steps. allN_eq: allN is allL over the
  list decNs2 reads (Pnp2115).

  len_rev, len_decB, allN, allL, allN_eq, ScanAt, scan_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2131
import found.Pnp2130

namespace Found.Pnp2132

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp2109 (decB)
open Found.Pnp2114 (DecBAt Pos revOnto decb_run)
open Found.Pnp2115 (vR decNs2)
open Found.Pnp2123 (tB)

theorem len_rev : forall (l a : List Bool), (revOnto l a).length = l.length + a.length
  | [], a => (Nat.zero_add _).symm
  | b :: l, a => by
    show (revOnto l (b :: a)).length = l.length + 1 + a.length
    rw [len_rev l (b :: a)]
    show l.length + (a.length + 1) = l.length + 1 + a.length
    rw [Nat.add_comm a.length 1, Nat.add_assoc]

theorem len_decB : forall z : List Bool, (decB z).1.length <= z.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: [] => Nat.zero_le _
  | true :: b :: r => by
    show (decB r).1.length + 1 <= r.length + 1 + 1
    exact Nat.le_trans (Nat.add_le_add_right (len_decB r) 1) (Nat.le_succ _)

/-- f holds for the first M numbers read from z. -/
def allN (f : Nat -> Bool) : Nat -> List Bool -> Bool
  | 0, _ => true
  | M + 1, z => f (vR (decB z).1) && allN f M (decB z).2

def allL (f : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | v :: l => f v && allL f l

theorem allN_eq (f : Nat -> Bool) : forall (M : Nat) (z : List Bool), allN f M z = allL f (decNs2 M z).1
  | 0, _ => rfl
  | M + 1, z => by
    show (f (vR (decB z).1) && allN f M (decB z).2) = (f (vR (decB z).1) && allL f (decNs2 M (decB z).2).1)
    rw [allN_eq f M (decB z).2]

structure ScanAt (q : List IIns) (o k2 C pp X t oB oC E : Nat) : Prop where
  pc : inthI q o = some (.base (.pop C E (o + 1) (o + 1)))
  dec : DecBAt q (o + 1) k2 pp X t oB
  clr : ClrAt q oC X o

/-- The four registers the loop changes. -/
def Off4 (pp C X t : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i pp = false -> Nat.beq i C = false -> Nat.beq i X = false -> Nat.beq i t = false -> y i = x i

theorem fin_le (a b M S : Nat) (ha : a <= S) (hb : b <= M * S + 1) : a + b <= (M + 1) * S + 1 := by
  rw [Nat.succ_mul, Nat.add_right_comm (M * S) S 1]
  have e : S + (M * S + 1) = M * S + 1 + S := Nat.add_comm _ _
  rw [<- e]
  exact Nat.add_le_add ha hb

section
variable (xs : List (List Bool)) (q : List IIns) (o k2 C pp X t oB oC E Out : Nat) (he : ScanAt q o k2 C pp X t oB oC E)
  (hpt : Nat.beq pp t = false) (hXp : Nat.beq X pp = false) (hXt : Nat.beq X t = false)
  (hpX : Nat.beq pp X = false) (htX : Nat.beq t X = false)
  (hCp : Nat.beq C pp = false) (hCX : Nat.beq C X = false) (hCt : Nat.beq C t = false)
  (hpC : Nat.beq pp C = false) (htC : Nat.beq t C = false)
  (Inv : (Nat -> List Bool) -> Prop) (f : Nat -> Bool) (Kb : Nat)
  (hI : forall x y : Nat -> List Bool, Inv x -> Off4 pp C X t x y -> Inv y)
  (hb : forall x, Inv x -> x t = [] -> Exists fun N => Exists fun y => N <= Kb /\
    IRuns xs q N oB x (tB (f (binV (x X))) oC Out) y /\ forall i, y i = x i)
include he hpt hXp hXt hpX htX hCp hCX hCt hpC htC hI hb

theorem scan_run (B : Nat) : forall (M : Nat) (z : List Bool) (x : Nat -> List Bool) (lp : List Bool),
    x C = onesL M -> x pp = lp -> Pos xs k2 (binV lp) z -> lp.length + z.length <= B -> x X = [] -> x t = [] -> Inv x ->
    Exists fun N => Exists fun y => IRuns xs q N o x (tB (allN f M z) E Out) y /\ Off4 pp C X t x y /\ y t = [] /\
      N <= M * (1 + (B + 1) * (12 * B + 30) + Kb + (B + 1)) + 1
  | 0, z, x, lp, hC, _, _, _, _, ht, _ =>
    ⟨1, x, irun1_pop_nil xs q o C E (o + 1) (o + 1) he.pc x hC, fun _ _ _ _ _ => rfl, ht,
      Nat.le_add_left 1 _⟩
  | M + 1, z, x, lp, hC, hp, hP, hB, hX, ht, hInv => by
    have R1 : IRuns xs q 1 o x (o + 1) (upd x C (onesL M)) := irun1_pop_cons xs q o C E (o + 1) (o + 1) he.pc x true (onesL M) hC
    have x1p : upd x C (onesL M) pp = lp := by rw [upd_other x C pp _ hpC]; exact hp
    have x1t : upd x C (onesL M) t = [] := by rw [upd_other x C t _ htC]; exact ht
    have x1X : upd x C (onesL M) X = [] := by rw [upd_other x C X _ (Found.Pnp1289.hcd' _ _ hCX)]; exact hX
    obtain ⟨N2, y2, l', b2, R2, p2, P2, L2, t2, d2, k2'⟩ := decb_run xs q (o + 1) k2 pp X t oB he.dec hpt hXp hXt hpX htX
      B z (upd x C (onesL M)) lp [] x1p x1t x1X hP hB
    have f2 : Off4 pp C X t x y2 := fun i a c b d => by
      rw [k2' i a d b b, upd_other x C i _ c]
    have i2 : Inv y2 := hI x y2 hInv f2
    obtain ⟨N3, y3, b3, R3, e3⟩ := hb y2 i2 t2
    have v2 : binV (y2 X) = vR (decB z).1 := by rw [d2]; rfl
    rw [v2] at R3
    have S1 : (z.length + 1) * (12 * B + 30) <= (B + 1) * (12 * B + 30) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hB) 1)
    have base : 1 + N2 + N3 <= 1 + (B + 1) * (12 * B + 30) + Kb :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans b2 S1) 1) b3
    have top : forall a, a <= 1 + (B + 1) * (12 * B + 30) + Kb + (B + 1) ->
        a <= (M + 1) * (1 + (B + 1) * (12 * B + 30) + Kb + (B + 1)) + 1 := fun a h => by
      rw [Nat.succ_mul]
      exact Nat.le_trans h (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    have R123 := iruns_seq xs q (1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q 1 N2 _ _ _ _ _ _ R1 R2) R3
    cases cf : f (vR (decB z).1) with
    | false =>
      rw [cf] at R123
      have v : allN f (M + 1) z = false := by
        show (f (vR (decB z).1) && allN f M (decB z).2) = false
        rw [cf]; rfl
      rw [v]
      exact ⟨1 + N2 + N3, y3, R123, fun i a c b d => by rw [e3 i]; exact f2 i a c b d, by rw [e3 t]; exact t2,
        top _ (Nat.le_trans base (Nat.le_add_right _ _))⟩
    | true =>
      rw [cf] at R123
      obtain ⟨y4, R4, y4X, k4⟩ := clr_run xs q oC X o he.clr (revOnto (decB z).1 []) y3 (by rw [e3 X]; exact d2)
      have f4 : Off4 pp C X t y2 y4 := fun i _ _ b _ => by rw [k4 i b, e3 i]
      have y4C : y4 C = onesL M := by
        rw [k4 C hCX, e3 C, k2' C hCp hCt hCX hCX]; exact upd_same x C (onesL M)
      have y4p : y4 pp = l' := by rw [k4 pp hpX, e3 pp]; exact p2
      have y4t : y4 t = [] := by rw [k4 t htX, e3 t]; exact t2
      have f24 : Off4 pp C X t x y4 := fun i a c b d => by rw [f4 i a c b d]; exact f2 i a c b d
      obtain ⟨N5, y5, R5, f5, t5, b5⟩ := scan_run B M (decB z).2 y4 l' y4C y4p P2 L2 y4X y4t (hI x y4 hInv f24)
      have v : allN f (M + 1) z = allN f M (decB z).2 := by
        show (f (vR (decB z).1) && allN f M (decB z).2) = _
        rw [cf]; rfl
      rw [v]
      have wl : (revOnto (decB z).1 []).length + 1 <= B + 1 := by
        rw [len_rev]
        exact Nat.add_le_add_right (Nat.le_trans (len_decB z) (Nat.le_trans (Nat.le_add_left _ _) hB)) 1
      refine ⟨1 + N2 + N3 + ((revOnto (decB z).1 []).length + 1) + N5, y5,
        iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R123 R4) R5,
        fun i a c b d => by rw [f5 i a c b d]; exact f24 i a c b d, t5, ?_⟩
      have h1 : 1 + N2 + N3 + ((revOnto (decB z).1 []).length + 1) <= 1 + (B + 1) * (12 * B + 30) + Kb + (B + 1) :=
        Nat.add_le_add base wl
      exact fin_le _ _ _ _ h1 b5

end

end Found.Pnp2132

#print axioms Found.Pnp2132.len_rev
#print axioms Found.Pnp2132.len_decB
#print axioms Found.Pnp2132.allN_eq
#print axioms Found.Pnp2132.fin_le
#print axioms Found.Pnp2132.scan_run

/-
  T330 piece 2141. found/Pnp2141 -- the look-ahead scan loop with length bounds (route (a)-2, concrete checker
  H10 step (v), part (E6) F5 (d)). scanTL_run is scanT_run (Pnp2140) that also bounds, at either exit, the
  lengths of the position register (at most B), of the number register (at most B) and of the counter (at
  most M), so that a loop that clears them afterwards has a step bound; the body is also given that the number
  register holds at most B bits and that the remaining count is at most the bound Mx of the loop. allT_const: a body that ignores the
  rest gives the plain scan value allN (Pnp2132).

  allT_const, scanTL_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2140
import found.Pnp1326

namespace Found.Pnp2141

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
open Found.Pnp2132 (ScanAt Off4 fin_le len_rev len_decB allN)
open Found.Pnp2140 (allT)

theorem allT_const (f : Nat -> Bool) : forall (M : Nat) (z : List Bool), allT (fun n _ _ => f n) M z = allN f M z
  | 0, _ => rfl
  | M + 1, z => by
    show (f (vR (decB z).1) && allT _ M (decB z).2) = (f (vR (decB z).1) && allN f M (decB z).2)
    rw [allT_const f M (decB z).2]

section
variable (xs : List (List Bool)) (q : List IIns) (o k2 C pp X t oB oC E Out : Nat) (he : ScanAt q o k2 C pp X t oB oC E)
  (hpt : Nat.beq pp t = false) (hXp : Nat.beq X pp = false) (hXt : Nat.beq X t = false)
  (hpX : Nat.beq pp X = false) (htX : Nat.beq t X = false)
  (hCp : Nat.beq C pp = false) (hCX : Nat.beq C X = false) (hCt : Nat.beq C t = false)
  (hpC : Nat.beq pp C = false) (htC : Nat.beq t C = false)
  (Inv : (Nat -> List Bool) -> Prop) (g : Nat -> Nat -> List Bool -> Bool) (Kb B Mx : Nat)
  (hI : forall x y : Nat -> List Bool, Inv x -> Off4 pp C X t x y -> Inv y)
  (hb : forall (x : Nat -> List Bool) (M : Nat) (z lp : List Bool), Inv x -> x t = [] -> x C = onesL M -> x pp = lp ->
    Pos xs k2 (binV lp) z -> lp.length + z.length <= B -> (x X).length <= B -> M <= Mx -> Exists fun N => Exists fun y => N <= Kb /\
    IRuns xs q N oB x (tB (g (binV (x X)) M z) oC Out) y /\ forall i, y i = x i)
include he hpt hXp hXt hpX htX hCp hCX hCt hpC htC hI hb

theorem scanTL_run : forall (M : Nat) (z : List Bool) (x : Nat -> List Bool) (lp : List Bool),
    M <= Mx -> x C = onesL M -> x pp = lp -> Pos xs k2 (binV lp) z -> lp.length + z.length <= B -> x X = [] -> x t = [] -> Inv x ->
    Exists fun N => Exists fun y => IRuns xs q N o x (tB (allT g M z) E Out) y /\ Off4 pp C X t x y /\ y t = [] /\
      (y pp).length <= B /\ (y X).length <= B /\ (y C).length <= M /\
      N <= M * (1 + (B + 1) * (12 * B + 30) + Kb + (B + 1)) + 1
  | 0, z, x, lp, _, hC, hp, _, hB, hX, ht, _ =>
    ⟨1, x, irun1_pop_nil xs q o C E (o + 1) (o + 1) he.pc x hC, fun _ _ _ _ _ => rfl, ht,
      by rw [hp]; exact Nat.le_trans (Nat.le_add_right _ _) hB, by rw [hX]; exact Nat.zero_le _, by rw [hC]; exact Nat.le_refl 0,
      Nat.le_add_left 1 _⟩
  | M + 1, z, x, lp, hM, hC, hp, hP, hB, hX, ht, hInv => by
    have R1 : IRuns xs q 1 o x (o + 1) (upd x C (onesL M)) := irun1_pop_cons xs q o C E (o + 1) (o + 1) he.pc x true (onesL M) hC
    have x1p : upd x C (onesL M) pp = lp := by rw [upd_other x C pp _ hpC]; exact hp
    have x1t : upd x C (onesL M) t = [] := by rw [upd_other x C t _ htC]; exact ht
    have x1X : upd x C (onesL M) X = [] := by rw [upd_other x C X _ (Found.Pnp1289.hcd' _ _ hCX)]; exact hX
    obtain ⟨N2, y2, l', b2, R2, p2, P2, L2, t2, d2, k2'⟩ := decb_run xs q (o + 1) k2 pp X t oB he.dec hpt hXp hXt hpX htX
      B z (upd x C (onesL M)) lp [] x1p x1t x1X hP hB
    have f2 : Off4 pp C X t x y2 := fun i a c b d => by
      rw [k2' i a d b b, upd_other x C i _ c]
    have i2 : Inv y2 := hI x y2 hInv f2
    have y2C : y2 C = onesL M := by
      rw [k2' C hCp hCt hCX hCX]; exact upd_same x C (onesL M)
    obtain ⟨N3, y3, b3, R3, e3⟩ := hb y2 M (decB z).2 l' i2 t2 y2C p2 P2 L2
      (by rw [d2, len_rev]; exact Nat.le_trans (len_decB z) (Nat.le_trans (Nat.le_add_left _ _) hB)) (Nat.le_of_succ_le hM)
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
    cases cf : g (vR (decB z).1) M (decB z).2 with
    | false =>
      rw [cf] at R123
      have v : allT g (M + 1) z = false := by
        show (g (vR (decB z).1) M (decB z).2 && allT g M (decB z).2) = false
        rw [cf]; rfl
      rw [v]
      have lX : (y3 X).length <= B := by
        rw [e3 X, d2, len_rev]
        exact Nat.le_trans (len_decB z) (Nat.le_trans (Nat.le_add_left _ _) hB)
      exact ⟨1 + N2 + N3, y3, R123, fun i a c b d => by rw [e3 i]; exact f2 i a c b d, by rw [e3 t]; exact t2,
        by rw [e3 pp, p2]; exact Nat.le_trans (Nat.le_add_right _ _) L2, lX,
        by rw [e3 C, y2C, Found.Pnp1326.len_ones1]; exact Nat.le_succ M,
        top _ (Nat.le_trans base (Nat.le_add_right _ _))⟩
    | true =>
      rw [cf] at R123
      obtain ⟨y4, R4, y4X, k4⟩ := clr_run xs q oC X o he.clr (revOnto (decB z).1 []) y3 (by rw [e3 X]; exact d2)
      have f4 : Off4 pp C X t y2 y4 := fun i _ _ b _ => by rw [k4 i b, e3 i]
      have y4C : y4 C = onesL M := by
        rw [k4 C hCX, e3 C]; exact y2C
      have y4p : y4 pp = l' := by rw [k4 pp hpX, e3 pp]; exact p2
      have y4t : y4 t = [] := by rw [k4 t htX, e3 t]; exact t2
      have f24 : Off4 pp C X t x y4 := fun i a c b d => by rw [f4 i a c b d]; exact f2 i a c b d
      obtain ⟨N5, y5, R5, f5, t5, lp5, lX5, lC5, b5⟩ := scanTL_run M (decB z).2 y4 l' (Nat.le_of_succ_le hM) y4C y4p P2 L2 y4X y4t (hI x y4 hInv f24)
      have v : allT g (M + 1) z = allT g M (decB z).2 := by
        show (g (vR (decB z).1) M (decB z).2 && allT g M (decB z).2) = _
        rw [cf]; rfl
      rw [v]
      have wl : (revOnto (decB z).1 []).length + 1 <= B + 1 := by
        rw [len_rev]
        exact Nat.add_le_add_right (Nat.le_trans (len_decB z) (Nat.le_trans (Nat.le_add_left _ _) hB)) 1
      refine ⟨1 + N2 + N3 + ((revOnto (decB z).1 []).length + 1) + N5, y5,
        iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R123 R4) R5,
        fun i a c b d => by rw [f5 i a c b d]; exact f24 i a c b d, t5, lp5, lX5, Nat.le_trans lC5 (Nat.le_succ M), ?_⟩
      have h1 : 1 + N2 + N3 + ((revOnto (decB z).1 []).length + 1) <= 1 + (B + 1) * (12 * B + 30) + Kb + (B + 1) :=
        Nat.add_le_add base wl
      exact fin_le _ _ _ _ h1 b5

end

end Found.Pnp2141

#print axioms Found.Pnp2141.allT_const
#print axioms Found.Pnp2141.scanTL_run

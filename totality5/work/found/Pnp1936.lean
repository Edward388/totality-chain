/-
  T330 piece 1936. found/Pnp1936 -- the block family of the clocked simulator with a moving end label (route
  (a)-2, concrete checker H10-i): field bl of SimEAt (Pnp1506) asks that the block of instruction n of P, whose
  clock-empty exit goes to Z + 2 n, sits at w + 8 n. wcatZ lays these blocks out one after another (block a has
  exit Z + 2 a), len_wcatZ gives its length 8 |P|, placed_wcatZ puts block n at 8 n inside it, and
  bl_of_code turns a program holding wcatZ at w into the field bl.

  wcatZ, len_wcatZ, placed_wcatZ, inth_some, bl_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1304
import found.Pnp1921

namespace Found.Pnp1936

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1304 (PlacedAt wBlk len_app len_wBlk placed_app placed_pre e8)

/-- Blocks of P from index a; block a exits to Z + 2 a when the clock is empty. -/
def wcatZ (T Z w L : Nat) : Nat -> List IIns -> List IIns
  | _, [] => []
  | a, ins :: P => wBlk T T (Z + 2 * a) w L a ins ++ wcatZ T Z w L (a + 1) P

theorem len_wcatZ (T Z w L : Nat) : forall (a : Nat) (P : List IIns), (wcatZ T Z w L a P).length = 8 * P.length
  | _, [] => rfl
  | a, ins :: P => by
    show (wBlk T T (Z + 2 * a) w L a ins ++ wcatZ T Z w L (a + 1) P).length = 8 * (P.length + 1)
    rw [len_app, len_wBlk, len_wcatZ T Z w L (a + 1) P, Nat.mul_succ, Nat.add_comm]

/-- Block n of P sits at 8 n. -/
theorem placed_wcatZ (T Z w L : Nat) : forall (P : List IIns) (a n : Nat) (ins : IIns), inthI P n = some ins ->
    PlacedAt (wcatZ T Z w L a P) (8 * n) (wBlk T T (Z + 2 * (a + n)) w L (a + n) ins)
  | [], _, _, _, h => nomatch h
  | i :: P, a, 0, ins, h => by
    cases h
    show PlacedAt (wBlk T T (Z + 2 * a) w L a i ++ wcatZ T Z w L (a + 1) P) (8 * 0)
      (wBlk T T (Z + 2 * (a + 0)) w L (a + 0) i)
    exact placed_app _ _ _ _ (fun j _ => by rw [Nat.mul_zero, Nat.zero_add]; rfl)
      (Nat.le_of_eq (by rw [Nat.mul_zero, Nat.zero_add]; rfl))
  | i :: P, a, n + 1, ins, h => by
    have ih := placed_wcatZ T Z w L P (a + 1) n ins h
    have hp := placed_pre (wBlk T T (Z + 2 * a) w L a i) (wcatZ T Z w L (a + 1) P) _ _ ih
    rw [len_wBlk, e8, Nat.add_assoc, Nat.add_comm 1 n] at hp
    exact hp

theorem inth_some : forall (L : List IIns) (j : Nat), j < L.length -> Exists fun ins => inthI L j = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | i :: _, 0, _ => Exists.intro i rfl
  | _ :: L, j + 1, h => inth_some L j (Nat.lt_of_succ_lt_succ h)

/-- A program holding wcatZ from w places block n at w + 8 n (the field bl of SimEAt). -/
theorem bl_of_code (q : List IIns) (T Z w : Nat) (P : List IIns) (h : CodeAt q w (wcatZ T Z w P.length 0 P)) :
    forall n ins, inthI P n = some ins -> PlacedAt q (w + 8 * n) (wBlk T T (Z + 2 * n) w P.length n ins) :=
  fun n ins hn j hj => by
    have hp := placed_wcatZ T Z w P.length P 0 n ins hn
    rw [Nat.zero_add] at hp
    have hj' : j < (wBlk T T (Z + 2 * n) w P.length n ins).length := hj
    match inth_some _ j hj' with
    | Exists.intro b hb =>
      have e1 : inthI (wcatZ T Z w P.length 0 P) (8 * n + j) = some b := (hp j hj).trans hb
      have e2 := h (8 * n + j) b e1
      rw [<- Nat.add_assoc] at e2
      exact e2.trans hb.symm

end Found.Pnp1936

#print axioms Found.Pnp1936.wcatZ
#print axioms Found.Pnp1936.len_wcatZ
#print axioms Found.Pnp1936.placed_wcatZ
#print axioms Found.Pnp1936.inth_some
#print axioms Found.Pnp1936.bl_of_code

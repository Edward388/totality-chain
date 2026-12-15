/-
  T330 piece 1536. found/Pnp1536 -- making the binary number 2^s (route (a)-2, PNP_MAP note 91
  progress 169, step (c2-c)): the next skeleton position of a register is its bottom plus the window
  size 2^s. Pow2At q o U Z E pushes one bit on Z and then, for every entry of U, one zero bit on Z
  (four instructions).
  pow_val: binV (zB n ++ [true]) = 2^n. pow2_run: from l in U and Z empty the run ends at E with
  Z = zB |l| ++ [true] (value 2^|l|), U empty, every other register as at the start.

  Pow2At; pow_val, zloop_run, pow2_run.
    * Pow2At; pow_val, pow2_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1534
import found.Pnp1352
import found.Pnp1234

namespace Found.Pnp1536

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_push irun1_jmp)
open Found.Pnp1179 (pw)
open Found.Pnp1352 (zB)
open Found.Pnp1534 (bsel_same)

/-- The gadget making 2^|U|. -/
structure Pow2At (q : List IIns) (o U Z E : Nat) : Prop where
  i0 : inthI q o = some (.base (.push Z true))
  i1 : inthI q (o + 1) = some (.base (.pop U E (o + 2) (o + 2)))
  i2 : inthI q (o + 2) = some (.base (.push Z false))
  i3 : inthI q (o + 3) = some (.base (.jmp (o + 1)))

theorem pow_val : forall n : Nat, binV (zB n ++ true :: []) = pw 2 n
  | 0 => rfl
  | n + 1 => by
    show 2 * binV (zB n ++ true :: []) = 2 * pw 2 n
    rw [pow_val n]

/-- The zero loop. -/
theorem zloop_run (xs : List (List Bool)) (q : List IIns) (o U Z E : Nat) (he : Pow2At q o U Z E)
    (hUZ : Nat.beq U Z = false) (hZU : Nat.beq Z U = false) :
    forall (l z : List Bool) (x : Nat -> List Bool), x U = l -> x Z = z ->
      Exists fun N => Exists fun y => IRuns xs q N (o + 1) x E y /\ y Z = zB l.length ++ z /\ y U = [] /\
        forall i, Nat.beq i U = false -> Nat.beq i Z = false -> y i = x i
  | [], z, x, hU, hZ => ⟨1, x, irun1_pop_nil xs q (o + 1) U E (o + 2) (o + 2) he.i1 x hU, hZ, hU, fun _ _ _ => rfl⟩
  | c :: l, z, x, hU, hZ => by
    have R0 := irun1_pop_cons xs q (o + 1) U E (o + 2) (o + 2) he.i1 x c l hU
    rw [bsel_same] at R0
    have R1 := irun1_push xs q (o + 2) Z false he.i2 (upd x U l)
    have R2 := irun1_jmp xs q (o + 3) (o + 1) he.i3 (upd (upd x U l) Z (false :: upd x U l Z))
    have z1 : upd (upd x U l) Z (false :: upd x U l Z) Z = false :: z := by
      rw [upd_same, upd_other x U Z l hZU, hZ]
    have u1 : upd (upd x U l) Z (false :: upd x U l Z) U = l := by
      rw [upd_other _ Z U _ hUZ, upd_same]
    obtain ⟨N, y, R, yz, yu, fr⟩ := zloop_run xs q o U Z E he hUZ hZU l (false :: z) _ u1 z1
    refine ⟨_, y, iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R2) R, ?_, yu,
      fun i iU iZ => (fr i iU iZ).trans ((upd_other _ Z i _ iZ).trans (upd_other x U i l iU))⟩
    rw [yz]
    exact (Found.Pnp1352.zB_cons l.length z)

/-- The run making 2^|U|. -/
theorem pow2_run (xs : List (List Bool)) (q : List IIns) (o U Z E : Nat) (he : Pow2At q o U Z E)
    (hUZ : Nat.beq U Z = false) (hZU : Nat.beq Z U = false)
    (l : List Bool) (x : Nat -> List Bool) (hU : x U = l) (hZ : x Z = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x E y /\ y Z = zB l.length ++ true :: [] /\
      binV (y Z) = pw 2 l.length /\ y U = [] /\
      forall i, Nat.beq i U = false -> Nat.beq i Z = false -> y i = x i := by
  have R0 := irun1_push xs q o Z true he.i0 x
  have z0 : upd x Z (true :: x Z) Z = true :: [] := by rw [upd_same, hZ]
  obtain ⟨N, y, R, yz, yu, fr⟩ := zloop_run xs q o U Z E he hUZ hZU l (true :: []) (upd x Z (true :: x Z))
    ((upd_other x Z U _ hUZ).trans hU) z0
  refine ⟨_, y, iruns_seq xs q 1 N _ _ _ _ _ _ R0 R, yz, by rw [yz]; exact pow_val l.length, yu,
    fun i iU iZ => (fr i iU iZ).trans (upd_other x Z i _ iZ)⟩

end Found.Pnp1536

#print axioms Found.Pnp1536.pow_val
#print axioms Found.Pnp1536.zloop_run
#print axioms Found.Pnp1536.pow2_run

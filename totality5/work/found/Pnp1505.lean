/-
  T330 piece 1505. found/Pnp1505 -- the pc ladder (route (a)-2, PNP_MAP note 91 progress 136): a
  ladder at Z turns the place where a run arrives into a unary count. LadAt q Z u E L: Z holds
  jmp E, and for a < L the place Z + 2 (a + 1) holds push u true followed by jmp (Z + 2 a).
  lad_run: from Z + 2 a (a <= L) the run reaches E in 2 a + 1 steps with onesL a put in front of
  u and every other register kept. With the exits Ef a = Z + 2 a of srunE (Pnp1504) the end pc of
  a block simulation lands in u.

  LadAt; ones_app, lad_run.
    * LadAt; lad_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1504

namespace Found.Pnp1505

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp779 (onesL)

/-- The ladder at Z. -/
structure LadAt (q : List IIns) (Z u E L : Nat) : Prop where
  i0 : inthI q Z = some (.base (.jmp E))
  ip : forall a, a < L -> inthI q (Z + 2 * (a + 1)) = some (.base (.push u true))
  ij : forall a, a < L -> inthI q (Z + 2 * (a + 1) + 1) = some (.base (.jmp (Z + 2 * a)))

theorem ones_app : forall (a : Nat) (l : List Bool), onesL a ++ true :: l = onesL (a + 1) ++ l
  | 0, _ => rfl
  | a + 1, l => congrArg (List.cons true) (ones_app a l)

/-- The run down the ladder. -/
theorem lad_run (xs : List (List Bool)) (q : List IIns) (Z u E L : Nat) (h : LadAt q Z u E L) :
    forall (a : Nat), a <= L -> forall (x : Nat -> List Bool),
      Exists fun y => IRuns xs q (2 * a + 1) (Z + 2 * a) x E y /\ y u = onesL a ++ x u /\
        forall i, Nat.beq i u = false -> y i = x i
  | 0, _, x => ⟨x, irun1_jmp xs q Z E h.i0 x, rfl, fun _ _ => rfl⟩
  | a + 1, ha, x => by
    have hl : a < L := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) ha
    have s1 := irun1_push xs q (Z + 2 * (a + 1)) u true (h.ip a hl) x
    have s2 := irun1_jmp xs q (Z + 2 * (a + 1) + 1) (Z + 2 * a) (h.ij a hl) (upd x u (true :: x u))
    obtain ⟨y, R, yu, yk⟩ := lad_run xs q Z u E L h a (Nat.le_of_lt hl) (upd x u (true :: x u))
    have R2 := iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2
    have R3 := iruns_seq xs q (1 + 1) (2 * a + 1) _ _ _ _ _ _ R2 R
    have e : 1 + 1 + (2 * a + 1) = 2 * (a + 1) + 1 := by
      show 2 + (2 * a + 1) = 2 * a + 2 + 1
      rw [Nat.add_comm 2 (2 * a + 1), Nat.add_assoc]
    rw [e] at R3
    refine ⟨y, R3, ?_, ?_⟩
    · rw [yu, upd_same]; exact ones_app a (x u)
    · intro i hi; rw [yk i hi, upd_other x u i _ hi]

end Found.Pnp1505

#print axioms Found.Pnp1505.ones_app
#print axioms Found.Pnp1505.lad_run

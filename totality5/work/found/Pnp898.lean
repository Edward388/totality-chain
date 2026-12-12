/-
  T330 piece 898. found/Pnp898 -- the replayed push (route (a)-2, route R1: in the pass for
  register r, a push of b on r is replayed by pushing b onto the replayed stack S; the bit b is
  held as a one-bit register B, as read from the instruction field).

  PushBitAt: a pop of B at o (exits eE, e0, e1); at e0 a push of false onto S and at e1 a push of
  true, each followed by a jump to the exit d; at eE a jump to d. With B = [b] the run reaches d in
  three steps with S = b :: s, B empty and every other register kept (pushbit_run).
    * PushBitAt; pushbit_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp801
import found.Pnp831

namespace Found.Pnp898

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_cons irun1_push irun1_jmp)
open Found.Pnp831 (beq_symm)

structure PushBitAt (q : List IIns) (o B S eE e0 e1 d : Nat) : Prop where
  pb : inthI q o = some (.base (.pop B eE e0 e1))
  u0 : inthI q e0 = some (.base (.push S false))
  j0 : inthI q (e0 + 1) = some (.base (.jmp d))
  u1 : inthI q e1 = some (.base (.push S true))
  j1 : inthI q (e1 + 1) = some (.base (.jmp d))

theorem pushbit_run (xs : List (List Bool)) (q : List IIns) (o B S eE e0 e1 d : Nat) (h : PushBitAt q o B S eE e0 e1 d)
    (hBS : Nat.beq B S = false) (b : Bool) (s : List Bool) (x : Nat -> List Bool) (hB : x B = [b]) (hS : x S = s) :
    Exists fun y => IRuns xs q 3 o x d y /\ y S = b :: s /\ y B = [] /\
      forall r, Nat.beq r B = false -> Nat.beq r S = false -> y r = x r := by
  have R1 := irun1_pop_cons xs q o B eE e0 e1 h.pb x b [] hB
  have sB : upd x B [] S = s := by rw [upd_other x B S _ (beq_symm _ _ hBS)]; exact hS
  cases b with
  | false =>
    have R2 := irun1_push xs q e0 S false h.u0 (upd x B [])
    have R3 := irun1_jmp xs q (e0 + 1) d h.j0 (upd (upd x B []) S (false :: upd x B [] S))
    refine ⟨_, iruns_seq xs q 2 1 o (e0 + 1) d x _ _ (iruns_seq xs q 1 1 o e0 (e0 + 1) x _ _ R1 R2) R3, ?_, ?_, ?_⟩
    · rw [upd_same, sB]
    · rw [upd_other _ S B _ hBS, upd_same]
    · intro r rB rS
      rw [upd_other _ S r _ rS, upd_other _ B r _ rB]
  | true =>
    have R2 := irun1_push xs q e1 S true h.u1 (upd x B [])
    have R3 := irun1_jmp xs q (e1 + 1) d h.j1 (upd (upd x B []) S (true :: upd x B [] S))
    refine ⟨_, iruns_seq xs q 2 1 o (e1 + 1) d x _ _ (iruns_seq xs q 1 1 o e1 (e1 + 1) x _ _ R1 R2) R3, ?_, ?_, ?_⟩
    · rw [upd_same, sB]
    · rw [upd_other _ S B _ hBS, upd_same]
    · intro r rB rS
      rw [upd_other _ S r _ rS, upd_other _ B r _ rB]

end Found.Pnp898

#print axioms Found.Pnp898.pushbit_run

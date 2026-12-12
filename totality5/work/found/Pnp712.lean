/-
  T330 piece 712. found/Pnp712 -- the start tape of a register program with its home moved to cell h
  (route (a)-3, step (a3-2): the home far from the left end, Pnp709).

  shT h t puts h blank cells in front of the tape t, so that cell h + j holds cell j of t
  (shT_add). Laid lists, the marks of Inv and the registers move along (lay_sh, inv_sh, regs_sh), so
  the start tape of Pnp58 moved by h is S2-related, with home h, to the start configuration of the
  register program (start_S2h). Pnp57.rm_on_tm then runs the program on the track machine from home
  h, and with h = T + 1 the run stays inside the circuit width (Pnp709.inside_far).
    * shT; shT_add, lay_sh, inv_sh, regs_sh, start_S2h.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp58
import found.Pnp709

namespace Found.Pnp712

open Found.Pnp20 (Ins Cfg)
open Found.Pnp43 (Tape)
open Found.Pnp44 (TCk)
open Found.Pnp47 (Lay)
open Found.Pnp53 (Sim RegsAt)
open Found.Pnp56 (trA trV code mach)
open Found.Pnp57 (Inv S2)
open Found.Pnp58 (startT le_ex start_S2)

/-- h blank cells in front of t. -/
def shT : Nat -> Tape -> Tape
  | 0, t => t
  | h + 1, t => fun j i => match j with
    | 0 => false
    | j + 1 => shT h t j i

theorem shT_add (t : Tape) : forall h j i, shT h t (h + j) i = t j i
  | 0, j, i => by rw [Nat.zero_add]; rfl
  | h + 1, j, i => by
    rw [Nat.succ_add]
    exact shT_add t h j i

theorem lay_sh (t : Tape) (h a v : Nat) : forall (L : List Bool) (p : Nat), Lay t a v p L -> Lay (shT h t) a v (h + p) L
  | [], p, hl => by
    intro j hj
    obtain ⟨d, hd⟩ := le_ex (h + p) j hj
    rw [hd, Nat.add_assoc, shT_add]
    exact hl (p + d) (Nat.le_add_right p d)
  | x :: L, p, hl => by
    refine ⟨?_, ?_, ?_⟩
    · rw [shT_add]; exact hl.1
    · rw [shT_add]; exact hl.2.1
    · have q := lay_sh t h a v L (p + 1) hl.2.2
      rw [<- Nat.add_assoc] at q
      exact q

theorem inv_sh (t : Tape) (R h : Nat) (hi : Inv t R 0) : Inv (shT h t) R h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := shT_add t h 0 0
    rw [Nat.add_zero] at e
    rw [e]; exact hi.1
  · intro j hj
    obtain ⟨d, hd⟩ := le_ex (h + 1) j hj
    rw [hd, Nat.add_assoc, shT_add]
    exact hi.2.1 (1 + d) (Nat.le_add_right 1 d |> fun q => by rw [Nat.zero_add]; exact q)
  · have e := shT_add t h 1 1
    rw [e]; exact hi.2.2.1
  · intro j hj
    obtain ⟨d, hd⟩ := le_ex (h + 1 + 1) j hj
    rw [hd, Nat.add_assoc, Nat.add_assoc, shT_add]
    exact hi.2.2.2.1 (1 + (1 + d)) (by
      rw [Nat.zero_add, <- Nat.add_assoc]; exact Nat.le_add_right (1 + 1) d)
  · intro i hr
    have e := shT_add t h 0 (trA i)
    rw [Nat.add_zero] at e
    rw [e]; exact hi.2.2.2.2 i hr

theorem regs_sh (t : Tape) (R h : Nat) (x : Nat -> List Bool) (hr : RegsAt t trA (trV R) R 0 x) :
    RegsAt (shT h t) trA (trV R) R h x := by
  intro i hi
  exact lay_sh t h (trA i) (trV R i) _ (0 + 1) (hr i hi)

/-- The start tape moved to home h is S2-related to the start configuration. -/
theorem start_S2h (p : List Ins) (R W o h : Nat) (x : Nat -> List Bool) :
    S2 p R W h (TCk.mk (shT h (startT R x)) h (code W o)) (Cfg.mk o x) := by
  have s := start_S2 p R W o x
  exact ⟨⟨rfl, rfl, regs_sh _ R h x s.1.2.2⟩, inv_sh _ R h s.2⟩

end Found.Pnp712

#print axioms Found.Pnp712.shT_add
#print axioms Found.Pnp712.lay_sh
#print axioms Found.Pnp712.inv_sh
#print axioms Found.Pnp712.regs_sh
#print axioms Found.Pnp712.start_S2h

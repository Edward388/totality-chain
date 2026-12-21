/-
  T330 piece 2309. found/Pnp2309 -- a record is accepted exactly when its sorted events pass one neighbour pass
  (cell 3, (S1')).

  For a program p, input x and record t: Fe r l lists the events of register r at level l (from the height-annotated
  operations of register r along t), and inie gives the initial bit of register r at level l. Then (rec_sorted)
  RecOk p x t holds exactly when (1) every register below regB p passes the local height check, (2) the one-pass
  neighbour check gchk accepts the list of groups regsG Fe (|x| + |t|) 0 (regB p) -- all events sorted by (register,
  level, time) -- and (3) the record replays to the halting counter. This joins Pnp2302 (RecOk), Pnp2307 (finitely
  many levels), Pnp2306 (one neighbour pass) and Pnp2308 (sorted groups well formed).
    * Fe, inie, len_inpR, rec_sorted.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2302
import found.Pnp2307
import found.Pnp2308

namespace Found.Pnp2309

set_option autoImplicit false

open Found.Pnp20 (Ins selR)
open Found.Pnp59 (inpR)
open Found.Pnp2300 (stk replay)
open Found.Pnp2302 (regB RecOk)
open Found.Pnp2303 (ann hOK nthO revB)
open Found.Pnp2304 (opsOf len_opsOf)
open Found.Pnp2305 (Ev lev chkE)
open Found.Pnp2306 (gchk flat gchk_flat)
open Found.Pnp2307 (lev_big stk_levels)
open Found.Pnp2308 (regsG regs_wf allG_regs allRg_iff)

def Fe (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r l : Nat) : List Ev :=
  lev l (ann (inpR x r).length (opsOf p r 0 t))

def inie (x : List Bool) (k : Nat × Nat) : Option Bool := nthO (revB (inpR x k.1)) k.2

theorem len_inpR (x : List Bool) (r : Nat) : (inpR x r).length <= x.length := by
  show (selR (Nat.beq r 13) x []).length <= x.length
  cases Nat.beq r 13 with
  | true => exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem rec_sorted (p : List Ins) (x : List Bool) (t : List (Option Bool)) :
    Iff (RecOk p x t)
      ((forall r, r < regB p -> hOK (ann (inpR x r).length (opsOf p r 0 t)) = true) /\
        gchk (inie x) (flat (regsG (Fe p x t) (x.length + t.length) 0 (regB p))) = true /\
        replay p 0 t = p.length) := by
  rw [gchk_flat _ _ (regs_wf _ _ _), allG_regs]
  have hR := allRg_iff (inie x) (Fe p x t) (x.length + t.length) (regB p) 0
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · refine And.intro (fun r hr => ((stk_levels p r 0 (inpR x r) t).mp (h.1 r hr)).1) (And.intro ?_ h.2)
    refine hR.mpr (fun j l hj hl => ?_)
    rw [Nat.zero_add]
    have hs := ((stk_levels p j 0 (inpR x j) t).mp (h.1 j hj)).2
    cases Nat.lt_or_ge l ((inpR x j).length + t.length) with
    | inl hl2 => exact hs l hl2
    | inr hg =>
      have hg' : (inpR x j).length + (opsOf p j 0 t).length <= l := by rw [len_opsOf]; exact hg
      show chkE _ (lev l (ann (inpR x j).length (opsOf p j 0 t))) = true
      rw [lev_big l _ _ hg']
      rfl
  · refine And.intro (fun r hr => (stk_levels p r 0 (inpR x r) t).mpr (And.intro (h.1 r hr) (fun l hl => ?_))) h.2.2
    have h2 := hR.mp h.2.1 r l hr (Nat.lt_of_lt_of_le hl (Nat.add_le_add_right (len_inpR x r) t.length))
    rw [Nat.zero_add] at h2
    exact h2

end Found.Pnp2309
#print axioms Found.Pnp2309.Fe
#print axioms Found.Pnp2309.inie
#print axioms Found.Pnp2309.len_inpR
#print axioms Found.Pnp2309.rec_sorted

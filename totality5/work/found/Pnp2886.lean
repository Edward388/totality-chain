/-
  T330 piece 2886. found/Pnp2886 -- cell 3, step C2b-3e-11: moving a whole block, word by word.
  bmvP r s u moves the words of the block on top of r onto u, one word at a time (Pnp2876 moves a word as raw bits
  into the scratch register s, Pnp2878 writes it back onto u with its end mark), and stops after the end-of-block mark,
  which it removes. Each word keeps its bits; the order of the words is reversed (rcat). bmv_run: from 0 to the exit
  19, with r = rest, s empty again and every other register unchanged, in bmvN L steps.
    * bmvP, bmvN, bmv_run.
  CIC dependence: none.
-/
import found.Pnp2880
import found.Pnp2885
namespace Found.Pnp2886
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2869 (ne_sym)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI revApp_twice)
open Found.Pnp2876 (encW endB wmvP)
open Found.Pnp2878 (wencP)
open Found.Pnp2880 (wmv_run wmv_blk wenc_run)
open Found.Pnp2885 (catR rcat)

def bmvP (r s u : Nat) : List Ins :=
  shiftL 0 (wmvP r s) ++ ([.jmp 9, .jmp 19] ++ (shiftL 9 (wencP s u) ++ [.jmp 0]))

def bmvN : List (List Bool) -> Nat
  | [] => 3
  | w :: ws => (4 * w.length + 2) + 1 + (2 + (4 * w.length + 1)) + 1 + bmvN ws

theorem fragM (r s u : Nat) : Frag (bmvP r s u) 0 (wmvP r s) := fragAt_head 0 _ _
theorem fragE (r s u : Nat) : Frag (bmvP r s u) 9 (wencP s u) :=
  (fragAt_skip _ _ _ 9 _ (fragAt_skip [.jmp 9, .jmp 19] _ 0 9 _ (fragAt_head 9 (wencP s u) _)) : FragAt (bmvP r s u) 9 9 _)

/-- **Moving a whole block.** -/
theorem bmv_run (r s u : Nat) (hrs : Nat.beq r s = false) (hru : Nat.beq r u = false) (hsu : Nat.beq s u = false) :
    forall (L : List (List Bool)) (rest : List Bool) (x : Nat -> List Bool),
    x r = catR L (endB ++ rest) -> x s = [] ->
    Exists fun y : Nat -> List Bool => RunsI (bmvP r s u) (bmvN L) 0 x 19 y /\ y r = rest /\ y s = [] /\
      y u = rcat L (x u) /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i u = false -> y i = x i)
  | [], rest, x, hr, hs => by
    have r1 : RunsI (bmvP r s u) 2 0 x 8 (upd (upd x r (true :: rest)) r rest) :=
      runsI_fragI _ 0 _ (fragM r s u) 2 0 8 x _ (wmv_blk r s rest x hr)
    have r2 := run1I_jmp (bmvP r s u) 8 19 rfl (upd (upd x r (true :: rest)) r rest)
    have o : forall i, Nat.beq i r = false -> upd (upd x r (true :: rest)) r rest i = x i := fun i hi => by
      rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
    refine ⟨_, runsI_seq _ 2 1 0 8 19 x _ _ r1 r2, upd_same _ r rest, (o s (ne_sym r s hrs)).trans hs,
      o u (ne_sym r u hru), fun i hi _ _ => o i hi⟩
  | w :: ws, rest, x, hr, hs => by
    have ⟨y1, q1, a1r, a1s, o1⟩ := wmv_run r s hrs w (catR ws (endB ++ rest)) [] x hr hs
    have s1 : RunsI (bmvP r s u) (4 * w.length + 2) 0 x 7 y1 := runsI_fragI _ 0 _ (fragM r s u) _ 0 7 x y1 q1
    have s2 := run1I_jmp (bmvP r s u) 7 9 rfl y1
    have b1u : y1 u = x u := o1 u (ne_sym r u hru) (ne_sym s u hsu)
    have ⟨y2, q2, a2s, a2u, o2⟩ := wenc_run s u hsu (revApp w []) (x u) y1 a1s b1u
    have s3 : RunsI (bmvP r s u) (2 + (4 * (revApp w []).length + 1)) 9 y1 18 y2 :=
      runsI_fragI _ 9 _ (fragE r s u) _ 0 9 y1 y2 q2
    have eL : (revApp w []).length = w.length := Found.Pnp2883.len_revApp w []
    rw [eL] at s3
    have s4 := run1I_jmp (bmvP r s u) 18 0 rfl y2
    have b2r : y2 r = catR ws (endB ++ rest) := (o2 r hrs hru).trans a1r
    have ⟨y, q, ar, as, au, o⟩ := bmv_run r s u hrs hru hsu ws rest y2 b2r a2s
    have all := runsI_seq _ _ _ 0 0 19 x y2 y (runsI_seq _ _ _ 0 18 0 x y2 y2 (runsI_seq _ _ _ 0 9 18 x y1 y2
      (runsI_seq _ _ _ 0 7 9 x y1 y1 s1 s2) s3) s4) q
    refine ⟨y, all, ar, as, ?_, fun i hi his hiu => (o i hi his hiu).trans ((o2 i his hiu).trans (o1 i hi his))⟩
    rw [au, a2u, revApp_twice]
    rfl

end Found.Pnp2886

#print axioms Found.Pnp2886.fragM
#print axioms Found.Pnp2886.fragE
#print axioms Found.Pnp2886.bmv_run

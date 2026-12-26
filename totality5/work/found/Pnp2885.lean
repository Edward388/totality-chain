/-
  T330 piece 2885. found/Pnp2885 -- cell 3, step C2b-3e-10: one whole block pair.
  A block is its words (Pnp2876.encW, most significant bit first) followed by the end-of-block mark (catR).
  block_run runs pairP (Pnp2884) over a whole pair of blocks with words of equal widths, from 0 to its exit 64:
  the left block is used up (end mark included), the right block's words are used up, the left words are pushed
  onto register 2 and the sum words onto register 3, each in reverse order (rcat), scratch registers 4-8 are empty
  again and registers above 8 are unchanged. It takes the sum of wstep over the words plus 3 steps (blkN).
    * catR, rcat, sumW, sumL, SameL, blkN, block_run.
  CIC dependence: none.
-/
import found.Pnp2884
namespace Found.Pnp2885
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp)
open Found.Pnp2883 (runsI_fragI wcp_blk)
open Found.Pnp2876 (encW endB)
open Found.Pnp2872 (addBits)
open Found.Pnp2884 (pairP wstep fW word_step)

def catR : List (List Bool) -> List Bool -> List Bool
  | [], r => r
  | w :: ws, r => encW w ++ catR ws r

def rcat : List (List Bool) -> List Bool -> List Bool
  | [], acc => acc
  | w :: ws, acc => rcat ws (encW w ++ acc)

def sumW (a b : List Bool) : List Bool := revApp (addBits false (revApp a []) (revApp b [])) []

def sumL : List (List Bool) -> List (List Bool) -> List (List Bool)
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => sumW a b :: sumL as bs

def SameL : List (List Bool) -> List (List Bool) -> Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: as, b :: bs => a.length = b.length /\ SameL as bs

def blkN : List (List Bool) -> Nat
  | [] => 3
  | a :: as => wstep a.length + blkN as

/-- **One whole block pair.** -/
theorem block_run : forall (LA LB : List (List Bool)) (ra rb : List Bool) (x : Nat -> List Bool), SameL LA LB ->
    x 0 = catR LA (endB ++ ra) -> x 1 = catR LB rb -> x 4 = [] -> x 5 = [] -> x 6 = [] -> x 7 = [] -> x 8 = [] ->
    Exists fun y : Nat -> List Bool => RunsI pairP (blkN LA) 0 x 64 y /\ y 0 = ra /\ y 1 = rb /\
      y 2 = rcat LA (x 2) /\ y 3 = rcat (sumL LA LB) (x 3) /\
      y 4 = [] /\ y 5 = [] /\ y 6 = [] /\ y 7 = [] /\ y 8 = [] /\ (forall i, 8 < i -> y i = x i)
  | [], [], ra, rb, x, _, h0, h1, h4, h5, h6, h7, h8 => by
    have r := wcp_blk 0 4 5 ra x h0
    have s1 : RunsI pairP 2 0 x 10 (upd (upd x 0 (true :: ra)) 0 ra) := runsI_fragI pairP 0 _ fW 2 0 10 x _ r
    have s2 : RunsI pairP 1 10 (upd (upd x 0 (true :: ra)) 0 ra) 64 (upd (upd x 0 (true :: ra)) 0 ra) :=
      run1I_jmp pairP 10 64 rfl _
    have o : forall i, Nat.beq i 0 = false -> upd (upd x 0 (true :: ra)) 0 ra i = x i := fun i hi => by
      rw [upd_other _ 0 i _ hi]; exact upd_other x 0 i _ hi
    refine ⟨_, runsI_seq _ 2 1 0 10 64 x _ _ s1 s2, upd_same _ 0 ra, (o 1 rfl).trans h1, o 2 rfl, o 3 rfl,
      (o 4 rfl).trans h4, (o 5 rfl).trans h5, (o 6 rfl).trans h6, (o 7 rfl).trans h7, (o 8 rfl).trans h8, ?_⟩
    intro i hi
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    exact o _ rfl
  | [], _ :: _, _, _, _, hs, _, _, _, _, _, _, _ => nomatch hs
  | _ :: _, [], _, _, _, hs, _, _, _, _, _, _, _ => nomatch hs
  | a :: as, b :: bs, ra, rb, x, hs, h0, h1, h4, h5, h6, h7, h8 => by
    have ⟨y1, r1, a0, a1, a2, a3, a4, a5, a6, a7, a8, ao⟩ :=
      word_step a b (catR as (endB ++ ra)) (catR bs rb) x hs.1 h0 h1 h4 h5 h6 h7 h8
    have ⟨y, r, b0, b1, b2, b3, b4, b5, b6, b7, b8, bo⟩ :=
      block_run as bs ra rb y1 hs.2 a0 a1 a4 a5 a6 a7 a8
    refine ⟨y, runsI_seq _ _ _ 0 0 64 x y1 y r1 r, b0, b1, ?_, ?_, b4, b5, b6, b7, b8, fun i hi => (bo i hi).trans (ao i hi)⟩
    · rw [b2, a2]; rfl
    · rw [b3, a3]; rfl

end Found.Pnp2885

#print axioms Found.Pnp2885.block_run

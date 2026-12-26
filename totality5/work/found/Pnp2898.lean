/-
  T330 piece 2898. found/Pnp2898 -- cell 3, step C2c-3: one split pass on a block, as a register program.
  splP r s u0 u1 reads the block of masks on register r (each mask a word encW (b :: q), the block ended by endB), pops
  the head bit b of every mask and writes the rest q as a word on u0 (b = false) or u1 (b = true), using s as scratch
  (word move wmv, Pnp2876/2880, then re-encoding wenc, Pnp2878/2880, so the word keeps its order). spl_run: for a block
  M of non-empty masks it ends at 41 after splN M steps with r = rest, u0 = rcat (hd0 M) u0, u1 = rcat (hd1 M) u1
  (hd0, hd1 of Pnp2897), every other register unchanged; a mask of length l costs 8 l + 1 steps (splN_eq).
    * splP, fA, fB, fC, fD, NE, splN, spl_end, spl_w0, spl_w1, spl_run, splN_eq.
  CIC dependence: none.
-/
import found.Pnp2897
import found.Pnp2886
import lib.Semi
namespace Found.Pnp2898
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag)
open Found.Pnp2869 (ne_sym)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI revApp_twice len_revApp)
open Found.Pnp2876 (encW endB wmvP)
open Found.Pnp2878 (wencP)
open Found.Pnp2880 (wmv_run wenc_run)
open Found.Pnp2885 (catR rcat)
open Found.Pnp2897 (hd0 hd1)

def splP (r s u0 u1 : Nat) : List Ins :=
  [.pop r 41 1 2, .pop r 41 41 41, .pop r 41 3 22] ++ (shiftL 3 (wmvP r s) ++ ([.jmp 12, .jmp 41] ++
    (shiftL 12 (wencP s u0) ++ ([.jmp 0] ++ (shiftL 22 (wmvP r s) ++ ([.jmp 31, .jmp 41] ++
    (shiftL 31 (wencP s u1) ++ [.jmp 0])))))))

theorem fA (r s u0 u1 : Nat) : Frag (splP r s u0 u1) 3 (wmvP r s) :=
  (fragAt_skip _ _ 0 3 _ (fragAt_head 3 (wmvP r s) _) : FragAt (splP r s u0 u1) 3 3 _)
theorem fB (r s u0 u1 : Nat) : Frag (splP r s u0 u1) 12 (wencP s u0) :=
  (fragAt_skip _ _ _ 12 _ (fragAt_skip _ _ _ 12 _ (fragAt_skip [.jmp 12, .jmp 41] _ 0 12 _
    (fragAt_head 12 (wencP s u0) _))) : FragAt (splP r s u0 u1) 12 12 _)
theorem fC (r s u0 u1 : Nat) : Frag (splP r s u0 u1) 22 (wmvP r s) :=
  (fragAt_skip _ _ _ 22 _ (fragAt_skip _ _ _ 22 _ (fragAt_skip [.jmp 12, .jmp 41] _ _ 22 _
    (fragAt_skip _ _ _ 22 _ (fragAt_skip [.jmp 0] _ 0 22 _ (fragAt_head 22 (wmvP r s) _))))) :
    FragAt (splP r s u0 u1) 22 22 _)
theorem fD (r s u0 u1 : Nat) : Frag (splP r s u0 u1) 31 (wencP s u1) :=
  (fragAt_skip _ _ _ 31 _ (fragAt_skip _ _ _ 31 _ (fragAt_skip [.jmp 12, .jmp 41] _ _ 31 _
    (fragAt_skip _ _ _ 31 _ (fragAt_skip [.jmp 0] _ _ 31 _ (fragAt_skip _ _ _ 31 _
    (fragAt_skip [.jmp 31, .jmp 41] _ 0 31 _ (fragAt_head 31 (wencP s u1) _))))))) :
    FragAt (splP r s u0 u1) 31 31 _)

/-- every mask is non-empty. -/
def NE : List (List Bool) -> Prop
  | [] => True
  | [] :: _ => False
  | (_ :: _) :: M => NE M

def splN : List (List Bool) -> Nat
  | [] => 2
  | [] :: _ => 0
  | (_ :: q) :: M => 1 + 1 + (4 * q.length + 2) + 1 + (2 + (4 * q.length + 1)) + 1 + splN M

theorem spl_end (r s u0 u1 : Nat) (rest : List Bool) (x : Nat -> List Bool) (hr : x r = endB ++ rest) :
    RunsI (splP r s u0 u1) 2 0 x 41 (upd (upd x r (true :: rest)) r rest) := by
  have s1 := run1I_pop0 (splP r s u0 u1) 0 r 41 1 2 rfl x (true :: rest) hr
  have s2 := run1I_pop1 (splP r s u0 u1) 1 r 41 41 41 rfl _ rest (upd_same x r (true :: rest))
  exact runsI_seq _ 1 1 0 1 41 x _ _ s1 s2

/-- **A mask with head false.** -/
theorem spl_w0 (r s u0 u1 : Nat) (hrs : Nat.beq r s = false) (hru : Nat.beq r u0 = false) (hsu : Nat.beq s u0 = false)
    (q rest : List Bool) (x : Nat -> List Bool) (hr : x r = encW (false :: q) ++ rest) (hs : x s = []) :
    Exists fun y : Nat -> List Bool => RunsI (splP r s u0 u1)
      (1 + 1 + (4 * q.length + 2) + 1 + (2 + (4 * q.length + 1)) + 1) 0 x 0 y /\ y r = rest /\ y s = [] /\
      y u0 = encW q ++ x u0 /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i u0 = false -> y i = x i) := by
  have s1 := run1I_pop1 (splP r s u0 u1) 0 r 41 1 2 rfl x (false :: (encW q ++ rest)) hr
  have s2 := run1I_pop0 (splP r s u0 u1) 2 r 41 3 22 rfl _ (encW q ++ rest) (upd_same x r _)
  let x1 := upd (upd x r (false :: (encW q ++ rest))) r (encW q ++ rest)
  have o1 : forall i, Nat.beq i r = false -> x1 i = x i := fun i hi => by
    show upd (upd x r _) r _ i = x i
    rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  have ⟨y1, q1, a1r, a1s, b1⟩ := wmv_run r s hrs q rest [] x1 (upd_same _ r _) ((o1 s (ne_sym r s hrs)).trans hs)
  have t1 : RunsI (splP r s u0 u1) (4 * q.length + 2) 3 x1 10 y1 := runsI_fragI _ 3 _ (fA r s u0 u1) _ 0 7 x1 y1 q1
  have t2 := run1I_jmp (splP r s u0 u1) 10 12 rfl y1
  have c1 : y1 u0 = x u0 := (b1 u0 (ne_sym r u0 hru) (ne_sym s u0 hsu)).trans (o1 u0 (ne_sym r u0 hru))
  have ⟨y2, q2, a2s, a2u, b2⟩ := wenc_run s u0 hsu (revApp q []) (x u0) y1 a1s c1
  have t3 : RunsI (splP r s u0 u1) (2 + (4 * (revApp q []).length + 1)) 12 y1 21 y2 :=
    runsI_fragI _ 12 _ (fB r s u0 u1) _ 0 9 y1 y2 q2
  rw [len_revApp q []] at t3
  have t4 := run1I_jmp (splP r s u0 u1) 21 0 rfl y2
  have all := runsI_seq _ _ _ 0 21 0 x y2 y2 (runsI_seq _ _ _ 0 12 21 x y1 y2 (runsI_seq _ _ _ 0 10 12 x y1 y1
    (runsI_seq _ _ _ 0 3 10 x x1 y1 (runsI_seq _ 1 1 0 2 3 x _ _ s1 s2) t1) t2) t3) t4
  refine ⟨y2, all, (b2 r hrs hru).trans a1r, a2s, ?_, fun i hi his hiu => (b2 i his hiu).trans ((b1 i hi his).trans (o1 i hi))⟩
  rw [a2u, revApp_twice]

/-- **A mask with head true.** -/
theorem spl_w1 (r s u0 u1 : Nat) (hrs : Nat.beq r s = false) (hru : Nat.beq r u1 = false) (hsu : Nat.beq s u1 = false)
    (q rest : List Bool) (x : Nat -> List Bool) (hr : x r = encW (true :: q) ++ rest) (hs : x s = []) :
    Exists fun y : Nat -> List Bool => RunsI (splP r s u0 u1)
      (1 + 1 + (4 * q.length + 2) + 1 + (2 + (4 * q.length + 1)) + 1) 0 x 0 y /\ y r = rest /\ y s = [] /\
      y u1 = encW q ++ x u1 /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i u1 = false -> y i = x i) := by
  have s1 := run1I_pop1 (splP r s u0 u1) 0 r 41 1 2 rfl x (true :: (encW q ++ rest)) hr
  have s2 := run1I_pop1 (splP r s u0 u1) 2 r 41 3 22 rfl _ (encW q ++ rest) (upd_same x r _)
  let x1 := upd (upd x r (true :: (encW q ++ rest))) r (encW q ++ rest)
  have o1 : forall i, Nat.beq i r = false -> x1 i = x i := fun i hi => by
    show upd (upd x r _) r _ i = x i
    rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  have ⟨y1, q1, a1r, a1s, b1⟩ := wmv_run r s hrs q rest [] x1 (upd_same _ r _) ((o1 s (ne_sym r s hrs)).trans hs)
  have t1 : RunsI (splP r s u0 u1) (4 * q.length + 2) 22 x1 29 y1 := runsI_fragI _ 22 _ (fC r s u0 u1) _ 0 7 x1 y1 q1
  have t2 := run1I_jmp (splP r s u0 u1) 29 31 rfl y1
  have c1 : y1 u1 = x u1 := (b1 u1 (ne_sym r u1 hru) (ne_sym s u1 hsu)).trans (o1 u1 (ne_sym r u1 hru))
  have ⟨y2, q2, a2s, a2u, b2⟩ := wenc_run s u1 hsu (revApp q []) (x u1) y1 a1s c1
  have t3 : RunsI (splP r s u0 u1) (2 + (4 * (revApp q []).length + 1)) 31 y1 40 y2 :=
    runsI_fragI _ 31 _ (fD r s u0 u1) _ 0 9 y1 y2 q2
  rw [len_revApp q []] at t3
  have t4 := run1I_jmp (splP r s u0 u1) 40 0 rfl y2
  have all := runsI_seq _ _ _ 0 40 0 x y2 y2 (runsI_seq _ _ _ 0 31 40 x y1 y2 (runsI_seq _ _ _ 0 29 31 x y1 y1
    (runsI_seq _ _ _ 0 22 29 x x1 y1 (runsI_seq _ 1 1 0 2 22 x _ _ s1 s2) t1) t2) t3) t4
  refine ⟨y2, all, (b2 r hrs hru).trans a1r, a2s, ?_, fun i hi his hiu => (b2 i his hiu).trans ((b1 i hi his).trans (o1 i hi))⟩
  rw [a2u, revApp_twice]

/-- **One split pass on a block.** -/
theorem spl_run (r s u0 u1 : Nat) (hrs : Nat.beq r s = false) (hr0 : Nat.beq r u0 = false) (hr1 : Nat.beq r u1 = false)
    (hs0 : Nat.beq s u0 = false) (hs1 : Nat.beq s u1 = false) (h01 : Nat.beq u0 u1 = false) :
    forall (M : List (List Bool)) (rest : List Bool) (x : Nat -> List Bool), NE M ->
    x r = catR M (endB ++ rest) -> x s = [] ->
    Exists fun y : Nat -> List Bool => RunsI (splP r s u0 u1) (splN M) 0 x 41 y /\ y r = rest /\ y s = [] /\
      y u0 = rcat (hd0 M) (x u0) /\ y u1 = rcat (hd1 M) (x u1) /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i u0 = false -> Nat.beq i u1 = false -> y i = x i)
  | [], rest, x, _, hr, hs => by
    have o : forall i, Nat.beq i r = false -> upd (upd x r (true :: rest)) r rest i = x i := fun i hi => by
      rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
    exact ⟨_, spl_end r s u0 u1 rest x hr, upd_same _ r rest, (o s (ne_sym r s hrs)).trans hs,
      o u0 (ne_sym r u0 hr0), o u1 (ne_sym r u1 hr1), fun i hi _ _ _ => o i hi⟩
  | [] :: _, _, _, hn, _, _ => nomatch hn
  | (false :: q) :: M, rest, x, hn, hr, hs => by
    have ⟨y1, q1, a1r, a1s, a1u, b1⟩ := spl_w0 r s u0 u1 hrs hr0 hs0 q (catR M (endB ++ rest)) x hr hs
    have ⟨y, qy, ar, as, a0, a1, b⟩ := spl_run r s u0 u1 hrs hr0 hr1 hs0 hs1 h01 M rest y1 hn a1r a1s
    refine ⟨y, runsI_seq _ _ _ 0 0 41 x y1 y q1 qy, ar, as, ?_, ?_, fun i hi his h0 h1 => (b i hi his h0 h1).trans (b1 i hi his h0)⟩
    · rw [a0, a1u]; rfl
    · rw [a1, b1 u1 (ne_sym r u1 hr1) (ne_sym s u1 hs1) (ne_sym u0 u1 h01)]; rfl
  | (true :: q) :: M, rest, x, hn, hr, hs => by
    have ⟨y1, q1, a1r, a1s, a1u, b1⟩ := spl_w1 r s u0 u1 hrs hr1 hs1 q (catR M (endB ++ rest)) x hr hs
    have ⟨y, qy, ar, as, a0, a1, b⟩ := spl_run r s u0 u1 hrs hr0 hr1 hs0 hs1 h01 M rest y1 hn a1r a1s
    refine ⟨y, runsI_seq _ _ _ 0 0 41 x y1 y q1 qy, ar, as, ?_, ?_, fun i hi his h0 h1 => (b i hi his h0 h1).trans (b1 i hi his h1)⟩
    · rw [a0, b1 u0 (ne_sym r u0 hr0) (ne_sym s u0 hs0) h01]; rfl
    · rw [a1, a1u]; rfl

/-- the number of bits of a block of masks. -/
def bits : List (List Bool) -> Nat
  | [] => 0
  | q :: M => q.length + bits M

theorem splN_eq : forall (M : List (List Bool)), NE M -> splN M = 8 * bits M + M.length + 2
  | [], _ => rfl
  | [] :: _, hn => nomatch hn
  | (_ :: q) :: M, hn => by
    show 1 + 1 + (4 * q.length + 2) + 1 + (2 + (4 * q.length + 1)) + 1 + splN M = 8 * ((q.length + 1) + bits M) + (M.length + 1) + 2
    rw [splN_eq M hn]
    generalize q.length = a
    generalize bits M = b
    generalize M.length = c
    lib_nat

end Found.Pnp2898

#print axioms Found.Pnp2898.fA
#print axioms Found.Pnp2898.fB
#print axioms Found.Pnp2898.fC
#print axioms Found.Pnp2898.fD
#print axioms Found.Pnp2898.spl_end
#print axioms Found.Pnp2898.spl_w0
#print axioms Found.Pnp2898.spl_w1
#print axioms Found.Pnp2898.spl_run
#print axioms Found.Pnp2898.splN_eq

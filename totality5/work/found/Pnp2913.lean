/-
  T330 piece 2913. found/Pnp2913 -- cell 3, step C2d-1: reading the zeta table with any decider.
  sP Fp scans a table of words on register 9 (catR ws (endB ++ rest)): for every word w it moves w onto register 14
  (least significant bit first, value wordVal w), runs the decider Fp, which leaves the bit F (val s) on register 16,
  and pushes true onto register 15 when that bit is true (scan_run). So register 15 is non-empty exactly when F holds at
  some word (isNe_acc), and for the zeta table this is anyF F of the zeta tree (anyF_flat): the reading step of
  Williams' algorithm, with the symmetric function given by any register program that decides it.
    * len_shiftL, tl, sP, tailI, fW, fF, pushIf, accT, bc, wc, scN, scan_run, isNe, anyV, anyV_app, anyF_flat,
      isNe_acc, or_false', read_tree.
  CIC dependence: none.
-/
import found.Pnp2880
import found.Pnp2885
import found.Pnp2891
import found.Pnp2874
import lib.acc.AccSatTable
namespace Found.Pnp2913
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp nthI upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_push)
open Found.Pnp2882 (shiftL nthI_app_r)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2876 (encW endB wmvP)
open Found.Pnp2880 (wmv_run)
open Found.Pnp2885 (catR)
open Found.Pnp2873 (val)
open Found.Pnp2891 (wordVal mapV)
open Found.Pnp2874 (flat)
open LibAccZetaTree (BT)

theorem len_shiftL (o : Nat) : forall (P : List Ins), (shiftL o P).length = P.length
  | [] => rfl
  | _ :: P => congrArg (fun t => t + 1) (len_shiftL o P)

/-- the tail after the decider. -/
def tl (Fp : List Ins) : List Ins := [.pop 16 0 0 (12 + (Fp.length + 1)), .push 15 true, .jmp 0]

/-- the dispatch at the start of the scan. -/
def hd5 (Fp : List Ins) : List Ins :=
  [.pop 9 (12 + (Fp.length + 3)) 1 3, .pop 9 (12 + (Fp.length + 3)) 2 (12 + (Fp.length + 3)), .jmp 12,
    .push 9 true, .jmp 5]

/-- the scan program around the decider Fp; it stops at 12 + (|Fp| + 3). -/
def sP (Fp : List Ins) : List Ins :=
  hd5 Fp ++ (shiftL 5 (wmvP 9 14) ++ (shiftL 12 Fp ++ tl Fp))

theorem tailI (Fp : List Ins) (j : Nat) : nthI (sP Fp) (12 + (Fp.length + j)) = nthI (tl Fp) j := by
  have e : 12 + (Fp.length + j) = 5 + ((shiftL 5 (wmvP 9 14)).length + ((shiftL 12 Fp).length + j)) := by
    rw [len_shiftL, len_shiftL]
    exact (Nat.add_assoc 5 7 _)
  rw [e]
  show nthI (hd5 Fp ++ (shiftL 5 (wmvP 9 14) ++ (shiftL 12 Fp ++ tl Fp)))
    ((hd5 Fp).length + ((shiftL 5 (wmvP 9 14)).length + ((shiftL 12 Fp).length + j))) = _
  rw [nthI_app_r, nthI_app_r, nthI_app_r]

theorem fW (Fp : List Ins) : Found.Pnp21.Frag (sP Fp) 5 (wmvP 9 14) :=
  (fragAt_skip (hd5 Fp) _ 0 5 _ (fragAt_head 5 (wmvP 9 14) _) : FragAt (sP Fp) 5 5 _)

theorem fF (Fp : List Ins) : Found.Pnp21.Frag (sP Fp) 12 Fp :=
  (fragAt_skip (hd5 Fp) _ _ 12 _ (fragAt_skip (shiftL 5 (wmvP 9 14)) _ 0 12 _ (fragAt_head 12 Fp _)) :
    FragAt (sP Fp) 12 12 _)

def pushIf : Bool -> List Bool -> List Bool
  | true, t => true :: t
  | false, t => t

section
variable (F : Nat -> Bool) (cF : List Bool -> Nat)

def accT : List (List Bool) -> List Bool -> List Bool
  | [], t => t
  | w :: ws, t => accT ws (pushIf (F (wordVal w)) t)

def bc : Bool -> Nat
  | true => 2
  | false => 0

/-- steps to reach the decider. -/
def pcW : List Bool -> Nat
  | [] => 1 + 1 + 1
  | b :: l => 1 + 1 + 1 + (4 * (b :: l).length + 2)

/-- steps from the decider back to the start. -/
def poN (s : List Bool) : Nat := cF s + 1 + bc (F (val s))

/-- steps for one word. -/
def wc (w : List Bool) : Nat := pcW w + poN F cF (revApp w [])

def scN : List (List Bool) -> Nat
  | [] => 1 + 1
  | w :: ws => wc F cF w + scN ws
end

/-- **To the decider: the word moved onto register 14.** -/
theorem word_pre (Fp : List Ins) : forall (w : List Bool) (R : List Bool) (x : Nat -> List Bool),
    x 9 = encW w ++ R -> x 14 = [] ->
    Exists fun y : Nat -> List Bool => RunsI (sP Fp) (pcW w) 0 x 12 y /\ y 9 = R /\ y 14 = revApp w [] /\
      (forall i, Nat.beq i 9 = false -> Nat.beq i 14 = false -> y i = x i)
  | [], R, x, h9, h14 => by
    have s1 := run1I_pop0 (sP Fp) 0 9 (12 + (Fp.length + 3)) 1 3 rfl x (false :: R) h9
    have s2 := run1I_pop0 (sP Fp) 1 9 (12 + (Fp.length + 3)) 2 (12 + (Fp.length + 3)) rfl _ R
      (upd_same x 9 (false :: R))
    have s3 := run1I_jmp (sP Fp) 2 12 rfl (upd (upd x 9 (false :: R)) 9 R)
    have o : forall i, Nat.beq i 9 = false -> upd (upd x 9 (false :: R)) 9 R i = x i := fun i hi => by
      rw [upd_other _ 9 i _ hi]; exact upd_other x 9 i _ hi
    exact ⟨_, runsI_seq _ _ _ 0 2 12 x _ _ (runsI_seq _ 1 1 0 1 2 x _ _ s1 s2) s3, upd_same _ 9 R,
      (o 14 rfl).trans h14, fun i i9 _ => o i i9⟩
  | b :: l, R, x, h9, h14 => by
    have s1 := run1I_pop1 (sP Fp) 0 9 (12 + (Fp.length + 3)) 1 3 rfl x (b :: (encW l ++ R)) h9
    let x1 := upd x 9 (b :: (encW l ++ R))
    have s2 := run1I_push (sP Fp) 3 9 true rfl x1
    let x2 := upd x1 9 (true :: x1 9)
    have s3 := run1I_jmp (sP Fp) 4 5 rfl x2
    have o2 : forall i, Nat.beq i 9 = false -> x2 i = x i := fun i hi => by
      show upd x1 9 _ i = x i
      rw [upd_other _ 9 i _ hi]; exact upd_other x 9 i _ hi
    have c9 : x2 9 = encW (b :: l) ++ R := by
      show upd x1 9 _ 9 = _
      rw [upd_same]
      show true :: upd x 9 _ 9 = _
      rw [upd_same]; rfl
    have ⟨y, wm, y9, y14, yo⟩ := wmv_run 9 14 rfl (b :: l) R [] x2 c9 ((o2 14 rfl).trans h14)
    have q : RunsI (sP Fp) (4 * (b :: l).length + 2) 5 x2 12 y := runsI_fragI (sP Fp) 5 _ (fW Fp) _ 0 7 x2 y wm
    exact ⟨y, runsI_seq _ _ _ 0 5 12 x x2 y (runsI_seq _ _ _ 0 4 5 x x2 x2 (runsI_seq _ 1 1 0 3 4 x x1 x2 s1 s2) s3) q,
      y9, y14, fun i i9 i14 => (yo i i9 i14).trans (o2 i i9)⟩

/-- **The decider and the answer bit.** -/
theorem word_post (F : Nat -> Bool) (cF : List Bool -> Nat) (Fp : List Ins)
    (hF : forall (s : List Bool) (x : Nat -> List Bool), x 14 = s -> x 16 = [] ->
      Exists fun y : Nat -> List Bool => RunsI Fp (cF s) 0 x Fp.length y /\ y 14 = [] /\ y 16 = [F (val s)] /\
        (forall i, Nat.beq i 14 = false -> Nat.beq i 16 = false -> y i = x i))
    (s : List Bool) (x : Nat -> List Bool) (h14 : x 14 = s) (h16 : x 16 = []) :
    Exists fun y : Nat -> List Bool => RunsI (sP Fp) (poN F cF s) 12 x 0 y /\ y 14 = [] /\ y 16 = [] /\
      y 15 = pushIf (F (val s)) (x 15) /\
      (forall i, Nat.beq i 14 = false -> Nat.beq i 15 = false -> Nat.beq i 16 = false -> y i = x i) := by
  have ⟨y1, r1, a14, a16, ao⟩ := hF s x h14 h16
  have q1 : RunsI (sP Fp) (cF s) 12 x (12 + Fp.length) y1 := runsI_fragI (sP Fp) 12 Fp (fF Fp) _ 0 _ x y1 r1
  have t0 : nthI (sP Fp) (12 + Fp.length) = some (.pop 16 0 0 (12 + (Fp.length + 1))) := (tailI Fp 0).trans rfl
  have t1 : nthI (sP Fp) (12 + (Fp.length + 1)) = some (.push 15 true) := (tailI Fp 1).trans rfl
  have t2 : nthI (sP Fp) (12 + (Fp.length + 1) + 1) = some (.jmp 0) := (tailI Fp 2).trans rfl
  have o1 : forall i, Nat.beq i 16 = false -> upd y1 16 [] i = y1 i := fun i hi => upd_other y1 16 i [] hi
  show Exists fun y : Nat -> List Bool => RunsI (sP Fp) (cF s + 1 + bc (F (val s))) 12 x 0 y /\ _
  cases hb : F (val s) with
  | false =>
    rw [hb] at a16
    have s2 := run1I_pop0 (sP Fp) (12 + Fp.length) 16 0 0 (12 + (Fp.length + 1)) t0 y1 [] a16
    exact ⟨_, runsI_seq _ _ 1 12 _ 0 x y1 _ q1 s2, (o1 14 rfl).trans a14, upd_same y1 16 [],
      (o1 15 rfl).trans (ao 15 rfl rfl), fun i i14 _ i16 => (o1 i i16).trans (ao i i14 i16)⟩
  | true =>
    rw [hb] at a16
    have s2 := run1I_pop1 (sP Fp) (12 + Fp.length) 16 0 0 (12 + (Fp.length + 1)) t0 y1 [] a16
    let y2 := upd y1 16 []
    have s3 := run1I_push (sP Fp) (12 + (Fp.length + 1)) 15 true t1 y2
    let y3 := upd y2 15 (true :: y2 15)
    have s4 := run1I_jmp (sP Fp) (12 + (Fp.length + 1) + 1) 0 t2 y3
    have o3 : forall i, Nat.beq i 15 = false -> Nat.beq i 16 = false -> y3 i = y1 i := fun i i15 i16 => by
      show upd y2 15 _ i = _
      rw [upd_other _ 15 i _ i15]; exact o1 i i16
    have qq : RunsI (sP Fp) (cF s + 1 + 1 + 1) 12 x 0 y3 := runsI_seq _ (cF s + 1 + 1) 1 12 _ 0 x y3 y3
      (runsI_seq _ (cF s + 1) 1 12 _ _ x y2 y3 (runsI_seq _ (cF s) 1 12 _ _ x y1 y2 q1 s2) s3) s4
    refine ⟨y3, qq,
      (o3 14 rfl rfl).trans a14, ?_, ?_, fun i i14 i15 i16 => (o3 i i15 i16).trans (ao i i14 i16)⟩
    · show upd y2 15 _ 16 = []
      rw [upd_other _ 15 16 _ rfl]; exact upd_same y1 16 []
    · show upd y2 15 _ 15 = _
      rw [upd_same]
      show true :: upd y1 16 [] 15 = _
      rw [o1 15 rfl, ao 15 rfl rfl]
      rfl

/-- **The scan: one decider run per word, the true answers collected on register 15.** -/
theorem scan_run (F : Nat -> Bool) (cF : List Bool -> Nat) (Fp : List Ins)
    (hF : forall (s : List Bool) (x : Nat -> List Bool), x 14 = s -> x 16 = [] ->
      Exists fun y : Nat -> List Bool => RunsI Fp (cF s) 0 x Fp.length y /\ y 14 = [] /\ y 16 = [F (val s)] /\
        (forall i, Nat.beq i 14 = false -> Nat.beq i 16 = false -> y i = x i)) :
    forall (ws : List (List Bool)) (rest t : List Bool) (x : Nat -> List Bool),
    x 9 = catR ws (endB ++ rest) -> x 14 = [] -> x 16 = [] -> x 15 = t ->
    Exists fun y : Nat -> List Bool => RunsI (sP Fp) (scN F cF ws) 0 x (12 + (Fp.length + 3)) y /\ y 9 = rest /\
      y 15 = accT F ws t /\ y 14 = [] /\ y 16 = [] /\
      (forall i, Nat.beq i 9 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> Nat.beq i 16 = false -> y i = x i)
  | [], rest, t, x, h9, h14, h16, h15 => by
    have s1 := run1I_pop0 (sP Fp) 0 9 (12 + (Fp.length + 3)) 1 3 rfl x (true :: rest) h9
    have s2 := run1I_pop1 (sP Fp) 1 9 (12 + (Fp.length + 3)) 2 (12 + (Fp.length + 3)) rfl _ rest
      (upd_same x 9 (true :: rest))
    have o : forall i, Nat.beq i 9 = false -> upd (upd x 9 (true :: rest)) 9 rest i = x i := fun i hi => by
      rw [upd_other _ 9 i _ hi]; exact upd_other x 9 i _ hi
    exact ⟨_, runsI_seq _ 1 1 0 1 _ x _ _ s1 s2, upd_same _ 9 rest, (o 15 rfl).trans h15, (o 14 rfl).trans h14,
      (o 16 rfl).trans h16, fun i i9 _ _ _ => o i i9⟩
  | w :: ws, rest, t, x, h9, h14, h16, h15 => by
    have ⟨x4, q1, a9, a14, ao⟩ := word_pre Fp w (catR ws (endB ++ rest)) x h9 h14
    have ⟨y5, q2, b14, b16, b15, bo⟩ := word_post F cF Fp hF (revApp w []) x4 a14 ((ao 16 rfl rfl).trans h16)
    have e15 : y5 15 = pushIf (F (wordVal w)) t := by
      rw [b15, ao 15 rfl rfl, h15]
      rfl
    have ⟨y, q3, c9, c15, c14, c16, co⟩ := scan_run F cF Fp hF ws rest (pushIf (F (wordVal w)) t) y5
      ((bo 9 rfl rfl rfl).trans a9) b14 b16 e15
    refine ⟨y, runsI_seq _ _ _ 0 0 _ x y5 y (runsI_seq _ _ _ 0 12 0 x x4 y5 q1 q2) q3, c9, c15, c14, c16,
      fun i i9 i14 i15 i16 => ?_⟩
    rw [co i i9 i14 i15 i16, bo i i14 i15 i16, ao i i9 i14]

def isNe : List Bool -> Bool
  | [] => false
  | _ :: _ => true

def anyV (F : Nat -> Bool) : List Nat -> Bool
  | [] => false
  | v :: vs => F v || anyV F vs

theorem anyV_app (F : Nat -> Bool) : forall (a b : List Nat), anyV F (a ++ b) = (anyV F a || anyV F b)
  | [], _ => rfl
  | v :: a, b => by
    show (F v || anyV F (a ++ b)) = ((F v || anyV F a) || anyV F b)
    rw [anyV_app F a b]
    cases F v with
    | true => rfl
    | false => rfl

/-- **anyF reads the leaves in order.** -/
theorem anyF_flat (F : Nat -> Bool) : forall (t : BT), LibAccSatTable.anyF F t = anyV F (flat t)
  | .leaf v => by
    show F v = (F v || false)
    cases F v with
    | true => rfl
    | false => rfl
  | .node a b => by
    show (LibAccSatTable.anyF F a || LibAccSatTable.anyF F b) = anyV F (flat a ++ flat b)
    rw [anyV_app, anyF_flat F a, anyF_flat F b]

theorem or_true' : forall (a : Bool), (a || true) = true
  | true => rfl
  | false => rfl

/-- **Register 15 is non-empty exactly when F holds at some word.** -/
theorem isNe_acc (F : Nat -> Bool) : forall (ws : List (List Bool)) (t : List Bool),
    isNe (accT F ws t) = (anyV F (mapV ws) || isNe t)
  | [], _ => rfl
  | w :: ws, t => by
    show isNe (accT F ws (pushIf (F (wordVal w)) t)) = ((F (wordVal w) || anyV F (mapV ws)) || isNe t)
    rw [isNe_acc F ws]
    cases F (wordVal w) with
    | true => exact or_true' _
    | false => rfl

theorem or_false' : forall (a : Bool), (a || false) = a
  | true => rfl
  | false => rfl

/-- **The scan reads anyF F of the tree whose leaves the words hold.** -/
theorem read_tree (F : Nat -> Bool) (c : List (List Bool)) (t : BT) (hc : mapV c = flat t) :
    isNe (accT F c []) = LibAccSatTable.anyF F t := by
  rw [isNe_acc, hc, ← anyF_flat]
  exact or_false' _

end Found.Pnp2913

#print axioms Found.Pnp2913.len_shiftL
#print axioms Found.Pnp2913.tailI
#print axioms Found.Pnp2913.fW
#print axioms Found.Pnp2913.fF
#print axioms Found.Pnp2913.word_pre
#print axioms Found.Pnp2913.word_post
#print axioms Found.Pnp2913.scan_run
#print axioms Found.Pnp2913.anyV_app
#print axioms Found.Pnp2913.anyF_flat
#print axioms Found.Pnp2913.or_true'
#print axioms Found.Pnp2913.isNe_acc
#print axioms Found.Pnp2913.or_false'
#print axioms Found.Pnp2913.read_tree

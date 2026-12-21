/-
  T330 piece 2328. found/Pnp2328 -- one left-to-right pass over the sorted keys checks every level (cell 3, local
  check of a run record).

  cK reads the sorted keys of one register from left to right, decodes each key into (level, event) (decK, by the
  counting division of Pnp2327) and runs the level check of Pnp2305 (chkE): a write sets the current value, a read must
  agree with it and clears it, and when the level changes the current value restarts at the initial value ini l of
  the new level. On the level blocks in order followed by write-only padding it computes exactly the conjunction of
  chkE (ini l) (selL l A) over all levels l < L (check_sorted). So after sorting (Pnp2327 sorted_blocks) a single
  pass decides the per-level record check.
    * appN, evOf, decK, c0, cK, decK_key, beq_gt, reset, kL_t, kL_f, selL_t, selL_f, StLt, inside, blockE, HeadGe,
      head_kL, chkAll, gk_run, PadW, pad_run, check_sorted.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2327
import found.Pnp2306

namespace Found.Pnp2328

set_option autoImplicit false

open Found.Pnp2300 (beqO beq_eq)
open Found.Pnp2281 (beq_self)
open Found.Pnp2305 (Ev chkE)
open Found.Pnp2306 (band_assoc)
open Found.Pnp2323 (kb)
open Found.Pnp2324 (selL)
open Found.Pnp2325 (code code_lt kL)
open Found.Pnp2326 (gk)
open Found.Pnp2327 (dm dm_kb)

theorem appN : forall (x y z : List Nat), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | b :: x, y, z => congrArg (b :: ·) (appN x y z)

def evOf : Nat -> Ev
  | 0 => .W false
  | 1 => .W true
  | 2 => .R false
  | 3 => .R true
  | _ + 4 => .W false

def decK (B key : Nat) : Nat × Ev := ((dm B (dm 4 key).1).1, evOf (dm 4 key).2)

def c0 (ini : Nat -> Option Bool) (lv : Option Nat) (c : Option Bool) (l : Nat) : Option Bool :=
  match lv with
  | some l0 => (match Nat.beq l l0 with | true => c | false => ini l)
  | none => ini l

def cK (B : Nat) (ini : Nat -> Option Bool) : Option Nat -> Option Bool -> List Nat -> Bool
  | _, _, [] => true
  | lv, c, key :: rest => match (decK B key).2 with
    | .W b => cK B ini (some (decK B key).1) (some b) rest
    | .R b => beqO (c0 ini lv c (decK B key).1) (some b) && cK B ini (some (decK B key).1) none rest

theorem decK_key (B l s : Nat) (e : Ev) (hs : s < B) : decK B (kb 4 (kb B l s) (code e)) = (l, e) := by
  show ((dm B (dm 4 (kb 4 (kb B l s) (code e))).1).1, evOf (dm 4 (kb 4 (kb B l s) (code e))).2) = (l, e)
  rw [dm_kb 4 _ _ (code_lt e), dm_kb B l s hs]
  cases e with
  | W b => cases b <;> rfl
  | R b => cases b <;> rfl

theorem beq_gt (a b : Nat) (h : b < a) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => rw [beq_eq a b hb] at h; exact absurd h (Nat.lt_irrefl _)

def HeadNe (B l : Nat) : List Nat -> Prop
  | [] => True
  | key :: _ => Nat.beq (decK B key).1 l = false

theorem reset (B : Nat) (ini : Nat -> Option Bool) (l : Nat) (c : Option Bool) : forall rest : List Nat,
    HeadNe B l rest -> cK B ini (some l) c rest = cK B ini none none rest
  | [], _ => rfl
  | key :: rest, h => by
    have e : c0 ini (some l) c (decK B key).1 = c0 ini none none (decK B key).1 := by
      show (match Nat.beq (decK B key).1 l with | true => c | false => ini (decK B key).1) = ini (decK B key).1
      rw [h]
    show (match (decK B key).2 with
        | .W b => cK B ini (some (decK B key).1) (some b) rest
        | .R b => beqO (c0 ini (some l) c (decK B key).1) (some b) && cK B ini (some (decK B key).1) none rest) =
      (match (decK B key).2 with
        | .W b => cK B ini (some (decK B key).1) (some b) rest
        | .R b => beqO (c0 ini none none (decK B key).1) (some b) && cK B ini (some (decK B key).1) none rest)
    rw [e]

theorem kL_t (B l k s : Nat) (e : Ev) (A : List ((Nat × Nat) × Ev)) (h : Nat.beq k l = true) :
    kL B l (((k, s), e) :: A) = kb 4 (kb B l s) (code e) :: kL B l A := by
  show (match Nat.beq k l with | true => _ | false => kL B l A) = _
  rw [h]

theorem kL_f (B l k s : Nat) (e : Ev) (A : List ((Nat × Nat) × Ev)) (h : Nat.beq k l = false) :
    kL B l (((k, s), e) :: A) = kL B l A := by
  show (match Nat.beq k l with | true => kb 4 (kb B l s) (code e) :: kL B l A | false => kL B l A) = _
  rw [h]

theorem selL_t (l k s : Nat) (e : Ev) (A : List ((Nat × Nat) × Ev)) (h : Nat.beq k l = true) :
    selL l (((k, s), e) :: A) = e :: selL l A := by
  show (match Nat.beq k l with | true => e :: selL l A | false => selL l A) = _
  rw [h]

theorem selL_f (l k s : Nat) (e : Ev) (A : List ((Nat × Nat) × Ev)) (h : Nat.beq k l = false) :
    selL l (((k, s), e) :: A) = selL l A := by
  show (match Nat.beq k l with | true => e :: selL l A | false => selL l A) = _
  rw [h]

def StLt (B : Nat) : List ((Nat × Nat) × Ev) -> Prop
  | [] => True
  | ((_, s), _) :: A => s < B /\ StLt B A

theorem inside (B : Nat) (ini : Nat -> Option Bool) (l : Nat) (rest : List Nat) (hr : HeadNe B l rest) :
    forall (A : List ((Nat × Nat) × Ev)), StLt B A -> forall c : Option Bool,
    cK B ini (some l) c (kL B l A ++ rest) = (chkE c (selL l A) && cK B ini none none rest)
  | [], _, c => reset B ini l c rest hr
  | ((k, s), e) :: A, hA, c => by
    cases hb : Nat.beq k l with
    | false =>
      rw [kL_f B l k s e A hb, selL_f l k s e A hb]
      exact inside B ini l rest hr A hA.2 c
    | true =>
      have ek : k = l := beq_eq k l hb
      rw [kL_t B l k s e A hb, selL_t l k s e A hb]
      have hd := decK_key B l s e hA.1
      show (match (decK B (kb 4 (kb B l s) (code e))).2 with
          | .W b => cK B ini (some (decK B (kb 4 (kb B l s) (code e))).1) (some b) (kL B l A ++ rest)
          | .R b => beqO (c0 ini (some l) c (decK B (kb 4 (kb B l s) (code e))).1) (some b) &&
              cK B ini (some (decK B (kb 4 (kb B l s) (code e))).1) none (kL B l A ++ rest)) = _
      rw [hd]
      cases e with
      | W b => exact inside B ini l rest hr A hA.2 (some b)
      | R b =>
        show (beqO (match Nat.beq l l with | true => c | false => ini l) (some b) &&
          cK B ini (some l) none (kL B l A ++ rest)) = ((beqO c (some b) && chkE none (selL l A)) && cK B ini none none rest)
        rw [beq_self, inside B ini l rest hr A hA.2 none, band_assoc]

theorem blockE (B : Nat) (ini : Nat -> Option Bool) (l : Nat) (rest : List Nat) (hr : HeadNe B l rest) :
    forall (A : List ((Nat × Nat) × Ev)), StLt B A ->
    cK B ini none none (kL B l A ++ rest) = (chkE (ini l) (selL l A) && cK B ini none none rest)
  | [], _ => rfl
  | ((k, s), e) :: A, hA => by
    cases hb : Nat.beq k l with
    | false =>
      rw [kL_f B l k s e A hb, selL_f l k s e A hb]
      exact blockE B ini l rest hr A hA.2
    | true =>
      rw [kL_t B l k s e A hb, selL_t l k s e A hb]
      have hd := decK_key B l s e hA.1
      show (match (decK B (kb 4 (kb B l s) (code e))).2 with
          | .W b => cK B ini (some (decK B (kb 4 (kb B l s) (code e))).1) (some b) (kL B l A ++ rest)
          | .R b => beqO (c0 ini none none (decK B (kb 4 (kb B l s) (code e))).1) (some b) &&
              cK B ini (some (decK B (kb 4 (kb B l s) (code e))).1) none (kL B l A ++ rest)) = _
      rw [hd]
      cases e with
      | W b => exact inside B ini l rest hr A hA.2 (some b)
      | R b =>
        show (beqO (ini l) (some b) && cK B ini (some l) none (kL B l A ++ rest)) =
          ((beqO (ini l) (some b) && chkE none (selL l A)) && cK B ini none none rest)
        rw [inside B ini l rest hr A hA.2 none, band_assoc]

def HeadGe (B L : Nat) : List Nat -> Prop
  | [] => True
  | key :: _ => L <= (decK B key).1

theorem head_kL (B L : Nat) (rest : List Nat) (hr : HeadGe B (L + 1) rest) :
    forall (A : List ((Nat × Nat) × Ev)), StLt B A -> HeadGe B L (kL B L A ++ rest)
  | [], _ => by
    cases rest with
    | nil => exact True.intro
    | cons key r => exact Nat.le_trans (Nat.le_succ L) hr
  | ((k, s), e) :: A, hA => by
    cases hb : Nat.beq k L with
    | false =>
      rw [kL_f B L k s e A hb]
      exact head_kL B L rest hr A hA.2
    | true =>
      rw [kL_t B L k s e A hb]
      show L <= (decK B (kb 4 (kb B L s) (code e))).1
      rw [decK_key B L s e hA.1]
      exact Nat.le_refl L

theorem ne_of_ge (B L : Nat) : forall rest : List Nat, HeadGe B (L + 1) rest -> HeadNe B L rest
  | [], _ => True.intro
  | _ :: _, h => beq_gt _ _ h

def chkAll (ini : Nat -> Option Bool) (A : List ((Nat × Nat) × Ev)) : Nat -> Bool
  | 0 => true
  | L + 1 => chkAll ini A L && chkE (ini L) (selL L A)

theorem gk_run (B : Nat) (ini : Nat -> Option Bool) (A : List ((Nat × Nat) × Ev)) (hA : StLt B A) :
    forall (L : Nat) (rest : List Nat), HeadGe B L rest ->
    cK B ini none none (gk B A L ++ rest) = (chkAll ini A L && cK B ini none none rest)
  | 0, _, _ => rfl
  | L + 1, rest, hr => by
    show cK B ini none none ((gk B A L ++ kL B L A) ++ rest) = ((chkAll ini A L && chkE (ini L) (selL L A)) && _)
    rw [appN, gk_run B ini A hA L _ (head_kL B L rest hr A hA), blockE B ini L rest (ne_of_ge B L rest hr) A hA,
      band_assoc]

def PadW : List Nat -> Prop
  | [] => True
  | key :: P => (Exists fun q => key = kb 4 q 0) /\ PadW P

theorem pad_run (B : Nat) (ini : Nat -> Option Bool) : forall (P : List Nat), PadW P ->
    forall (lv : Option Nat) (c : Option Bool), cK B ini lv c P = true
  | [], _, _, _ => rfl
  | key :: P, hP, lv, c => by
    have ⟨q, hq⟩ := hP.1
    have e : (decK B key).2 = Ev.W false := by
      show evOf (dm 4 key).2 = Ev.W false
      rw [hq, dm_kb 4 q 0 (Nat.zero_lt_succ 3)]
      rfl
    show (match (decK B key).2 with
        | .W b => cK B ini (some (decK B key).1) (some b) P
        | .R b => beqO (c0 ini lv c (decK B key).1) (some b) && cK B ini (some (decK B key).1) none P) = true
    rw [e]
    exact pad_run B ini P hP.2 _ _

/-- One pass over the sorted keys (level blocks, then write-only padding above level L) is the check of every level. -/
theorem check_sorted (B L : Nat) (ini : Nat -> Option Bool) (A : List ((Nat × Nat) × Ev)) (hA : StLt B A)
    (P : List Nat) (hP : PadW P) (hg : HeadGe B L P) :
    cK B ini none none (gk B A L ++ P) = chkAll ini A L := by
  rw [gk_run B ini A hA L P hg, pad_run B ini P hP none none]
  cases chkAll ini A L <;> rfl

end Found.Pnp2328
#print axioms Found.Pnp2328.appN
#print axioms Found.Pnp2328.evOf
#print axioms Found.Pnp2328.decK
#print axioms Found.Pnp2328.c0
#print axioms Found.Pnp2328.cK
#print axioms Found.Pnp2328.decK_key
#print axioms Found.Pnp2328.beq_gt
#print axioms Found.Pnp2328.HeadNe
#print axioms Found.Pnp2328.reset
#print axioms Found.Pnp2328.kL_t
#print axioms Found.Pnp2328.kL_f
#print axioms Found.Pnp2328.selL_t
#print axioms Found.Pnp2328.selL_f
#print axioms Found.Pnp2328.StLt
#print axioms Found.Pnp2328.inside
#print axioms Found.Pnp2328.blockE
#print axioms Found.Pnp2328.HeadGe
#print axioms Found.Pnp2328.head_kL
#print axioms Found.Pnp2328.ne_of_ge
#print axioms Found.Pnp2328.chkAll
#print axioms Found.Pnp2328.gk_run
#print axioms Found.Pnp2328.PadW
#print axioms Found.Pnp2328.pad_run
#print axioms Found.Pnp2328.check_sorted

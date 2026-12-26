/-
  T330 piece 2872. found/Pnp2872 -- cell 3, step C2b-3a: a ripple-carry adder on the register machine.
  The zeta pass of lib/acc AccZetaTree adds table entries; on the register machine an entry is a fixed-width binary
  word, least significant bit first. addP a b s adds the words in registers a and b (same length w) bit by bit, the
  carry kept in the program counter (pcOf), and pushes the sum bits onto s, so s receives the sum reversed. It takes
  4 w + 1 steps and halts at 22 (add_run); a and b end empty and every other register is unchanged. The sum is
  addBits (modulo 2^w).
    * addBits, pcOf, addP, ne_sym, step_f00 ... step_t11, add_run.
  CIC dependence: none.
-/
import found.Pnp2869
namespace Found.Pnp2872
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other beq_refl')
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp2869 (run1_pop1 run1_pop0 run1_popE run1_push run1_jmp ne_sym)

/-- Sum of two words with carry c, least significant bit first, width of the first word. -/
def addBits : Bool -> List Bool -> List Bool -> List Bool
  | _, [], _ => []
  | c, a :: as, [] => xor c a :: addBits (c && a) as []
  | c, a :: as, b :: bs => xor c (xor a b) :: addBits ((a && b) || (c && xor a b)) as bs

def pcOf (c : Bool) : Nat := match c with | false => 0 | true => 11

def addP (a b s : Nat) : List Ins :=
  [.pop a 22 1 6, .pop b 22 2 4, .push s false, .jmp 0, .push s true, .jmp 0,
   .pop b 22 7 9, .push s true, .jmp 0, .push s false, .jmp 11,
   .pop a 22 12 17, .pop b 22 13 15, .push s true, .jmp 0, .push s false, .jmp 11,
   .pop b 22 18 20, .push s false, .jmp 11, .push s true, .jmp 11]

theorem step_f00 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = false :: as) (hb : x b = false :: bs) :
    Runs (addP a b s) 4 (pcOf false) x (pcOf false) (upd (upd (upd x a as) b bs) s (false :: x s)) := by
  have s1 := run1_pop0 (addP a b s) 0 a 22 1 6 rfl x as ha
  have hb1 : upd x a as b = false :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop0 (addP a b s) 1 b 22 2 4 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 2 s false rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 3 (pcOf false) rfl (upd (upd (upd x a as) b bs) s (false :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf false) 3 (pcOf false) x _ _
    (runs_seq _ 2 1 (pcOf false) 2 3 x _ _ (runs_seq _ 1 1 (pcOf false) 1 2 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_f01 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = false :: as) (hb : x b = true :: bs) :
    Runs (addP a b s) 4 (pcOf false) x (pcOf false) (upd (upd (upd x a as) b bs) s (true :: x s)) := by
  have s1 := run1_pop0 (addP a b s) 0 a 22 1 6 rfl x as ha
  have hb1 : upd x a as b = true :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop1 (addP a b s) 1 b 22 2 4 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 4 s true rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 5 (pcOf false) rfl (upd (upd (upd x a as) b bs) s (true :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf false) 5 (pcOf false) x _ _
    (runs_seq _ 2 1 (pcOf false) 4 5 x _ _ (runs_seq _ 1 1 (pcOf false) 1 4 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_f10 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = true :: as) (hb : x b = false :: bs) :
    Runs (addP a b s) 4 (pcOf false) x (pcOf false) (upd (upd (upd x a as) b bs) s (true :: x s)) := by
  have s1 := run1_pop1 (addP a b s) 0 a 22 1 6 rfl x as ha
  have hb1 : upd x a as b = false :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop0 (addP a b s) 6 b 22 7 9 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 7 s true rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 8 (pcOf false) rfl (upd (upd (upd x a as) b bs) s (true :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf false) 8 (pcOf false) x _ _
    (runs_seq _ 2 1 (pcOf false) 7 8 x _ _ (runs_seq _ 1 1 (pcOf false) 6 7 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_f11 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = true :: as) (hb : x b = true :: bs) :
    Runs (addP a b s) 4 (pcOf false) x (pcOf true) (upd (upd (upd x a as) b bs) s (false :: x s)) := by
  have s1 := run1_pop1 (addP a b s) 0 a 22 1 6 rfl x as ha
  have hb1 : upd x a as b = true :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop1 (addP a b s) 6 b 22 7 9 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 9 s false rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 10 (pcOf true) rfl (upd (upd (upd x a as) b bs) s (false :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf false) 10 (pcOf true) x _ _
    (runs_seq _ 2 1 (pcOf false) 9 10 x _ _ (runs_seq _ 1 1 (pcOf false) 6 9 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_t00 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = false :: as) (hb : x b = false :: bs) :
    Runs (addP a b s) 4 (pcOf true) x (pcOf false) (upd (upd (upd x a as) b bs) s (true :: x s)) := by
  have s1 := run1_pop0 (addP a b s) 11 a 22 12 17 rfl x as ha
  have hb1 : upd x a as b = false :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop0 (addP a b s) 12 b 22 13 15 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 13 s true rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 14 (pcOf false) rfl (upd (upd (upd x a as) b bs) s (true :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf true) 14 (pcOf false) x _ _
    (runs_seq _ 2 1 (pcOf true) 13 14 x _ _ (runs_seq _ 1 1 (pcOf true) 12 13 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_t01 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = false :: as) (hb : x b = true :: bs) :
    Runs (addP a b s) 4 (pcOf true) x (pcOf true) (upd (upd (upd x a as) b bs) s (false :: x s)) := by
  have s1 := run1_pop0 (addP a b s) 11 a 22 12 17 rfl x as ha
  have hb1 : upd x a as b = true :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop1 (addP a b s) 12 b 22 13 15 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 15 s false rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 16 (pcOf true) rfl (upd (upd (upd x a as) b bs) s (false :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf true) 16 (pcOf true) x _ _
    (runs_seq _ 2 1 (pcOf true) 15 16 x _ _ (runs_seq _ 1 1 (pcOf true) 12 15 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_t10 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = true :: as) (hb : x b = false :: bs) :
    Runs (addP a b s) 4 (pcOf true) x (pcOf true) (upd (upd (upd x a as) b bs) s (false :: x s)) := by
  have s1 := run1_pop1 (addP a b s) 11 a 22 12 17 rfl x as ha
  have hb1 : upd x a as b = false :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop0 (addP a b s) 17 b 22 18 20 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 18 s false rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 19 (pcOf true) rfl (upd (upd (upd x a as) b bs) s (false :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf true) 19 (pcOf true) x _ _
    (runs_seq _ 2 1 (pcOf true) 18 19 x _ _ (runs_seq _ 1 1 (pcOf true) 17 18 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem step_t11 (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false)
    (as bs : List Bool) (x : Nat -> List Bool) (ha : x a = true :: as) (hb : x b = true :: bs) :
    Runs (addP a b s) 4 (pcOf true) x (pcOf true) (upd (upd (upd x a as) b bs) s (true :: x s)) := by
  have s1 := run1_pop1 (addP a b s) 11 a 22 12 17 rfl x as ha
  have hb1 : upd x a as b = true :: bs := by rw [upd_other x a b as (ne_sym a b hab)]; exact hb
  have s2 := run1_pop1 (addP a b s) 17 b 22 18 20 rfl (upd x a as) bs hb1
  have s3 := run1_push (addP a b s) 20 s true rfl (upd (upd x a as) b bs)
  have s4 := run1_jmp (addP a b s) 21 (pcOf true) rfl (upd (upd (upd x a as) b bs) s (true :: upd (upd x a as) b bs s))
  have e : upd (upd x a as) b bs s = x s := by
    rw [upd_other _ b s bs (ne_sym b s hbs), upd_other x a s as (ne_sym a s has)]
  have all := runs_seq _ 3 1 (pcOf true) 21 (pcOf true) x _ _
    (runs_seq _ 2 1 (pcOf true) 20 21 x _ _ (runs_seq _ 1 1 (pcOf true) 17 20 x _ _ s1 s2) s3) s4
  rw [e] at all
  exact all

theorem sameLen_tail (a b : Bool) (as bs : List Bool) (h : (a :: as).length = (b :: bs).length) : as.length = bs.length :=
  Nat.succ.inj h

/-- **The adder: 4 w + 1 steps; s receives the sum reversed.** -/
theorem add_run (a b s : Nat) (hab : Nat.beq a b = false) (has : Nat.beq a s = false) (hbs : Nat.beq b s = false) :
    forall (as bs : List Bool) (c : Bool) (m : List Bool) (x : Nat -> List Bool), as.length = bs.length ->
    x a = as -> x b = bs -> x s = m ->
    Exists fun y : Nat -> List Bool => Runs (addP a b s) (4 * as.length + 1) (pcOf c) x 22 y /\
      y s = revApp (addBits c as bs) m /\ y a = [] /\ y b = [] /\
      (forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i s = false -> y i = x i)
  | [], bs, c, m, x, hl, ha, hb, hs => by
    have hb0 : bs = [] := match bs, hl with | [], _ => rfl
    refine ⟨x, ?_, hs, ha, hb.trans hb0, fun _ _ _ _ => rfl⟩
    cases c with
    | false => exact run1_popE (addP a b s) 0 a 22 1 6 rfl x ha
    | true => exact run1_popE (addP a b s) 11 a 22 12 17 rfl x ha
  | a0 :: as, [], _, _, _, hl, _, _, _ => absurd hl (fun h => Nat.noConfusion h)
  | a0 :: as, b0 :: bs, c, m, x, hl, ha, hb, hs => by
    have st : Runs (addP a b s) 4 (pcOf c) x (pcOf ((a0 && b0) || (c && xor a0 b0)))
        (upd (upd (upd x a as) b bs) s (xor c (xor a0 b0) :: x s)) := by
      cases c <;> cases a0 <;> cases b0
      · exact step_f00 a b s hab has hbs as bs x ha hb
      · exact step_f01 a b s hab has hbs as bs x ha hb
      · exact step_f10 a b s hab has hbs as bs x ha hb
      · exact step_f11 a b s hab has hbs as bs x ha hb
      · exact step_t00 a b s hab has hbs as bs x ha hb
      · exact step_t01 a b s hab has hbs as bs x ha hb
      · exact step_t10 a b s hab has hbs as bs x ha hb
      · exact step_t11 a b s hab has hbs as bs x ha hb
    let x1 := upd (upd (upd x a as) b bs) s (xor c (xor a0 b0) :: x s)
    have h1a : x1 a = as := by
      show upd (upd (upd x a as) b bs) s _ a = as
      rw [upd_other _ s a _ has, upd_other _ b a _ hab]; exact upd_same x a as
    have h1b : x1 b = bs := by
      show upd (upd (upd x a as) b bs) s _ b = bs
      rw [upd_other _ s b _ hbs]; exact upd_same _ b bs
    have h1s : x1 s = xor c (xor a0 b0) :: m := by
      show upd (upd (upd x a as) b bs) s _ s = _
      rw [upd_same, hs]
    have ⟨y, hy, hys, hya, hyb, hyo⟩ := add_run a b s hab has hbs as bs ((a0 && b0) || (c && xor a0 b0))
      (xor c (xor a0 b0) :: m) x1 (sameLen_tail a0 b0 as bs hl) h1a h1b h1s
    have all := runs_seq _ 4 (4 * as.length + 1) (pcOf c) _ 22 x x1 y st hy
    have en : 4 + (4 * as.length + 1) = 4 * (a0 :: as).length + 1 := by
      show 4 + (4 * as.length + 1) = 4 * (as.length + 1) + 1
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 4 (4 * as.length)]
    rw [en] at all
    refine ⟨y, all, hys, hya, hyb, fun i hia hib his => ?_⟩
    rw [hyo i hia hib his]
    show upd (upd (upd x a as) b bs) s _ i = x i
    rw [upd_other _ s i _ his, upd_other _ b i _ hib]; exact upd_other x a i as hia

end Found.Pnp2872

#print axioms Found.Pnp2872.step_f00
#print axioms Found.Pnp2872.step_f01
#print axioms Found.Pnp2872.step_f10
#print axioms Found.Pnp2872.step_f11
#print axioms Found.Pnp2872.step_t00
#print axioms Found.Pnp2872.step_t01
#print axioms Found.Pnp2872.step_t10
#print axioms Found.Pnp2872.step_t11
#print axioms Found.Pnp2872.sameLen_tail
#print axioms Found.Pnp2872.add_run

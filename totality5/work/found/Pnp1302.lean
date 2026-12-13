/-
  T330 piece 1302. found/Pnp1302 -- adding a binary number to a binary register (route (a)-2, step
  (viii), part (b3-8): record offsets of the checker are binary, so positions move by binary amounts.
  addL c a b is the least-significant-first sum of a, b and the carry c, written with all cases;
  binV_addL: its value is binV a + binV b + (1 if c). The gadget AddAtB q o p v t e is 48 instructions:
  two carry states pop a bit of p and a bit of v (an empty register reads 0), push the sum bit on t and
  move to the new carry state; when both are empty the last carry is pushed and t is moved back onto p
  (R1At). add_run: from a in p, b in v and t empty it ends at e with p = addL false a b, v and t empty,
  within 4 (|a| + |b|) + 4 + 3 |addL false a b| + 1 steps, keeping the other registers).

  addC, addL, cv, AddAtB, sAt; binV_addC, binV_addL, e4b, add_loopE, e4n, e4c, e4z, add_loop, add_run.
    * addL, AddAtB; binV_addL, add_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1296

namespace Found.Pnp1302

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA rA_rA len_rA app_nil2)
open Found.Pnp1296 (R1At r1_run)

/-- A carry added to a number. -/
def addC : Bool -> List Bool -> List Bool
  | false, [] => []
  | true, [] => [true]
  | false, y :: b => y :: addC false b
  | true, false :: b => true :: addC false b
  | true, true :: b => false :: addC true b

/-- The sum of a, b and a carry, least significant bit first. -/
def addL : Bool -> List Bool -> List Bool -> List Bool
  | c, [], b => addC c b
  | false, x :: a, [] => x :: addL false a []
  | false, false :: a, y :: b => y :: addL false a b
  | false, true :: a, false :: b => true :: addL false a b
  | false, true :: a, true :: b => false :: addL true a b
  | true, false :: a, [] => true :: addL false a []
  | true, true :: a, [] => false :: addL true a []
  | true, false :: a, false :: b => true :: addL false a b
  | true, false :: a, true :: b => false :: addL true a b
  | true, true :: a, false :: b => false :: addL true a b
  | true, true :: a, true :: b => true :: addL true a b

def cv : Bool -> Nat
  | false => 0
  | true => 1

theorem binV_addC : forall (c : Bool) (b : List Bool), binV (addC c b) = binV b + cv c
  | false, [] => rfl
  | true, [] => rfl
  | false, false :: b => by show 2 * binV (addC false b) = 2 * binV b + 0; rw [binV_addC false b]; rfl
  | false, true :: b => by show 2 * binV (addC false b) + 1 = 2 * binV b + 1 + 0; rw [binV_addC false b]; rfl
  | true, false :: b => by show 2 * binV (addC false b) + 1 = 2 * binV b + 1; rw [binV_addC false b]; rfl
  | true, true :: b => by
    show 2 * binV (addC true b) = 2 * binV b + 1 + 1
    rw [binV_addC true b]; show 2 * (binV b + 1) = 2 * binV b + 1 + 1; rw [Nat.mul_succ]

theorem binV_addL : forall (c : Bool) (a b : List Bool), binV (addL c a b) = binV a + binV b + cv c
  | c, [], b => by show binV (addC c b) = 0 + binV b + cv c; rw [binV_addC, Nat.zero_add]
  | false, false :: a, [] => by
    show 2 * binV (addL false a []) = 2 * binV a + 0 + 0
    rw [binV_addL false a []]; rfl
  | false, true :: a, [] => by
    show 2 * binV (addL false a []) + 1 = 2 * binV a + 1 + 0 + 0
    rw [binV_addL false a []]; rfl
  | false, false :: a, false :: b => by
    show 2 * binV (addL false a b) = 2 * binV a + 2 * binV b + 0
    rw [binV_addL false a b]; show 2 * (binV a + binV b + 0) = 2 * binV a + 2 * binV b + 0; lib_nat
  | false, false :: a, true :: b => by
    show 2 * binV (addL false a b) + 1 = 2 * binV a + (2 * binV b + 1) + 0
    rw [binV_addL false a b]; show 2 * (binV a + binV b + 0) + 1 = 2 * binV a + (2 * binV b + 1) + 0; lib_nat
  | false, true :: a, false :: b => by
    show 2 * binV (addL false a b) + 1 = (2 * binV a + 1) + (2 * binV b) + 0
    rw [binV_addL false a b]; show 2 * (binV a + binV b + 0) + 1 = (2 * binV a + 1) + (2 * binV b) + 0; lib_nat
  | false, true :: a, true :: b => by
    show 2 * binV (addL true a b) = (2 * binV a + 1) + (2 * binV b + 1) + 0
    rw [binV_addL true a b]; show 2 * (binV a + binV b + 1) = (2 * binV a + 1) + (2 * binV b + 1) + 0; lib_nat
  | true, false :: a, [] => by
    show 2 * binV (addL false a []) + 1 = (2 * binV a) + 0 + 1
    rw [binV_addL false a []]; show 2 * (binV a + 0 + 0) + 1 = (2 * binV a) + 0 + 1; lib_nat
  | true, true :: a, [] => by
    show 2 * binV (addL true a []) = (2 * binV a + 1) + 0 + 1
    rw [binV_addL true a []]; show 2 * (binV a + 0 + 1) = (2 * binV a + 1) + 0 + 1; lib_nat
  | true, false :: a, false :: b => by
    show 2 * binV (addL false a b) + 1 = (2 * binV a) + (2 * binV b) + 1
    rw [binV_addL false a b]; show 2 * (binV a + binV b + 0) + 1 = (2 * binV a) + (2 * binV b) + 1; lib_nat
  | true, false :: a, true :: b => by
    show 2 * binV (addL true a b) = (2 * binV a) + (2 * binV b + 1) + 1
    rw [binV_addL true a b]; show 2 * (binV a + binV b + 1) = (2 * binV a) + (2 * binV b + 1) + 1; lib_nat
  | true, true :: a, false :: b => by
    show 2 * binV (addL true a b) = (2 * binV a + 1) + (2 * binV b) + 1
    rw [binV_addL true a b]; show 2 * (binV a + binV b + 1) = (2 * binV a + 1) + (2 * binV b) + 1; lib_nat
  | true, true :: a, true :: b => by
    show 2 * binV (addL true a b) + 1 = (2 * binV a + 1) + (2 * binV b + 1) + 1
    rw [binV_addL true a b]; show 2 * (binV a + binV b + 1) + 1 = (2 * binV a + 1) + (2 * binV b + 1) + 1; lib_nat

/-- The adder at o: carry state 0 at o, carry state 1 at o + 20, done at o + 40 / o + 41, R1At at o + 43. -/
structure AddAtB (q : List IIns) (o p v t e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop p (o + 1) (o + 2) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.pop v (o + 40) (o + 4) (o + 6)))
  i2 : inthI q (o + 2) = some (.base (.pop v (o + 8) (o + 10) (o + 12)))
  i3 : inthI q (o + 3) = some (.base (.pop v (o + 14) (o + 16) (o + 18)))
  i4 : inthI q (o + 4) = some (.base (.push t false))
  i5 : inthI q (o + 5) = some (.base (.jmp o))
  i6 : inthI q (o + 6) = some (.base (.push t true))
  i7 : inthI q (o + 7) = some (.base (.jmp o))
  i8 : inthI q (o + 8) = some (.base (.push t false))
  i9 : inthI q (o + 9) = some (.base (.jmp o))
  i10 : inthI q (o + 10) = some (.base (.push t false))
  i11 : inthI q (o + 11) = some (.base (.jmp o))
  i12 : inthI q (o + 12) = some (.base (.push t true))
  i13 : inthI q (o + 13) = some (.base (.jmp o))
  i14 : inthI q (o + 14) = some (.base (.push t true))
  i15 : inthI q (o + 15) = some (.base (.jmp o))
  i16 : inthI q (o + 16) = some (.base (.push t true))
  i17 : inthI q (o + 17) = some (.base (.jmp o))
  i18 : inthI q (o + 18) = some (.base (.push t false))
  i19 : inthI q (o + 19) = some (.base (.jmp (o + 20)))
  i20 : inthI q (o + 20) = some (.base (.pop p (o + 21) (o + 22) (o + 23)))
  i21 : inthI q (o + 21) = some (.base (.pop v (o + 41) (o + 24) (o + 26)))
  i22 : inthI q (o + 22) = some (.base (.pop v (o + 28) (o + 30) (o + 32)))
  i23 : inthI q (o + 23) = some (.base (.pop v (o + 34) (o + 36) (o + 38)))
  i24 : inthI q (o + 24) = some (.base (.push t true))
  i25 : inthI q (o + 25) = some (.base (.jmp o))
  i26 : inthI q (o + 26) = some (.base (.push t false))
  i27 : inthI q (o + 27) = some (.base (.jmp (o + 20)))
  i28 : inthI q (o + 28) = some (.base (.push t true))
  i29 : inthI q (o + 29) = some (.base (.jmp o))
  i30 : inthI q (o + 30) = some (.base (.push t true))
  i31 : inthI q (o + 31) = some (.base (.jmp o))
  i32 : inthI q (o + 32) = some (.base (.push t false))
  i33 : inthI q (o + 33) = some (.base (.jmp (o + 20)))
  i34 : inthI q (o + 34) = some (.base (.push t false))
  i35 : inthI q (o + 35) = some (.base (.jmp (o + 20)))
  i36 : inthI q (o + 36) = some (.base (.push t false))
  i37 : inthI q (o + 37) = some (.base (.jmp (o + 20)))
  i38 : inthI q (o + 38) = some (.base (.push t true))
  i39 : inthI q (o + 39) = some (.base (.jmp (o + 20)))
  i40 : inthI q (o + 40) = some (.base (.jmp (o + 43)))
  i41 : inthI q (o + 41) = some (.base (.push t true))
  i42 : inthI q (o + 42) = some (.base (.jmp (o + 43)))
  r1 : R1At q (o + 43) p t e

def sAt (c : Bool) (o : Nat) : Nat :=
  match c with
  | false => o
  | true => o + 20

theorem e4b (n N : Nat) (h : N <= 4 * n + 4) : 4 + N <= 4 * (n + 1) + 4 := by
  have e : 4 * (n + 1) + 4 = 4 + (4 * n + 4) := by lib_nat
  rw [e]; exact Nat.add_le_add_left h 4

theorem add_loopE (xs : List (List Bool)) (q : List IIns) (o p v t e : Nat) (he : AddAtB q o p v t e)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false) :
    forall (b : List Bool) (c : Bool) (acc : List Bool) (x : Nat -> List Bool), x p = [] -> x v = b -> x t = acc ->
      Exists fun N => Exists fun y => N <= 4 * b.length + 4 /\ IRuns xs q N (sAt c o) x (o + 43) y /\
        y p = [] /\ y v = [] /\ y t = rA (addC c b) acc /\
        forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> y r = x r
  | [], false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_nil xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x hp
    let x1 := x
    have hv1 : x1 v = [] := hv
    have ht1 : x1 t = acc := ht
    have hp1 : x1 p = [] := hp
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun _ _ => rfl
    have s2 := irun1_pop_nil xs q (o + 1) v (o + 40) (o + 4) (o + 6) he.i1 x1 hv1
    let x2 := x1
    have hp2 : x2 p = [] := hp1
    have hv2 : x2 v = [] := hv1
    have ht2 : x2 t = acc := ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h _ => k1 r h
    have s3 := irun1_jmp xs q (o + 40) (o + 43) he.i40 x2
    exact ⟨1 + (1 + 1), x2, Nat.le_succ_of_le (Nat.le_refl 3), iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3),
      hp2, hv2, ht2, fun r h1 h2 _ => k2 r h1 h2⟩
  | [], true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_nil xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x hp
    let x1 := x
    have hv1 : x1 v = [] := hv
    have ht1 : x1 t = acc := ht
    have hp1 : x1 p = [] := hp
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun _ _ => rfl
    have s2 := irun1_pop_nil xs q (o + 21) v (o + 41) (o + 24) (o + 26) he.i21 x1 hv1
    let x2 := x1
    have hp2 : x2 p = [] := hp1
    have hv2 : x2 v = [] := hv1
    have ht2 : x2 t = acc := ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h _ => k1 r h
    have s3 := irun1_push xs q (o + 41) t true he.i41 x2
    have s4 := irun1_jmp xs q (o + 42) (o + 43) he.i42 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    refine ⟨1 + (1 + (1 + 1)), upd x2 t (true :: acc), Nat.le_refl 4,
      iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4)), ?_, ?_, upd_same x2 t _, ?_⟩
    · show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    · show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    · intro r h1 h2 h3; show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
  | false :: b, false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_nil xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x hp
    let x1 := x
    have hv1 : x1 v = false :: b := hv
    have ht1 : x1 t = acc := ht
    have hp1 : x1 p = [] := hp
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun _ _ => rfl
    have s2 := irun1_pop_cons xs q (o + 1) v (o + 40) (o + 4) (o + 6) he.i1 x1 false b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = [] := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 4) t false he.i4 x2
    have s4 := irun1_jmp xs q (o + 5) o he.i5 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = [] := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loopE xs q o p v t e he hpv hvp hpt htp hvt htv b false (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4b b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: b, false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_nil xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x hp
    let x1 := x
    have hv1 : x1 v = true :: b := hv
    have ht1 : x1 t = acc := ht
    have hp1 : x1 p = [] := hp
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun _ _ => rfl
    have s2 := irun1_pop_cons xs q (o + 1) v (o + 40) (o + 4) (o + 6) he.i1 x1 true b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = [] := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 6) t true he.i6 x2
    have s4 := irun1_jmp xs q (o + 7) o he.i7 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = [] := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loopE xs q o p v t e he hpv hvp hpt htp hvt htv b false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4b b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | false :: b, true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_nil xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x hp
    let x1 := x
    have hv1 : x1 v = false :: b := hv
    have ht1 : x1 t = acc := ht
    have hp1 : x1 p = [] := hp
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun _ _ => rfl
    have s2 := irun1_pop_cons xs q (o + 21) v (o + 41) (o + 24) (o + 26) he.i21 x1 false b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = [] := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 24) t true he.i24 x2
    have s4 := irun1_jmp xs q (o + 25) o he.i25 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = [] := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loopE xs q o p v t e he hpv hvp hpt htp hvt htv b false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4b b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: b, true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_nil xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x hp
    let x1 := x
    have hv1 : x1 v = true :: b := hv
    have ht1 : x1 t = acc := ht
    have hp1 : x1 p = [] := hp
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun _ _ => rfl
    have s2 := irun1_pop_cons xs q (o + 21) v (o + 41) (o + 24) (o + 26) he.i21 x1 true b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = [] := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 26) t false he.i26 x2
    have s4 := irun1_jmp xs q (o + 27) (o + 20) he.i27 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = [] := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt true o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loopE xs q o p v t e he hpv hvp hpt htp hvt htv b true (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4b b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩

theorem e4n (n m N : Nat) (h : N <= 4 * (n + m) + 4) : 4 + N <= 4 * (n + 1 + m) + 4 := by
  have e : 4 * (n + 1 + m) + 4 = 4 + (4 * (n + m) + 4) := by lib_nat
  rw [e]; exact Nat.add_le_add_left h 4

theorem e4c (n m N : Nat) (h : N <= 4 * (n + m) + 4) : 4 + N <= 4 * (n + 1 + (m + 1)) + 4 := by
  have e : 4 * (n + 1 + (m + 1)) + 4 = 4 + (4 * (n + m) + 4) + 4 := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left h 4) (Nat.le_add_right _ 4)

theorem e4z (m N : Nat) (h : N <= 4 * m + 4) : N <= 4 * (0 + m) + 4 := by rw [Nat.zero_add]; exact h

theorem add_loop (xs : List (List Bool)) (q : List IIns) (o p v t e : Nat) (he : AddAtB q o p v t e)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false) :
    forall (a b : List Bool) (c : Bool) (acc : List Bool) (x : Nat -> List Bool), x p = a -> x v = b -> x t = acc ->
      Exists fun N => Exists fun y => N <= 4 * (a.length + b.length) + 4 /\ IRuns xs q N (sAt c o) x (o + 43) y /\
        y p = [] /\ y v = [] /\ y t = rA (addL c a b) acc /\
        forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> y r = x r
  | [], b, c, acc, x, hp, hv, ht => by
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loopE xs q o p v t e he hpv hvp hpt htp hvt htv b c acc x hp hv ht
    exact ⟨N, y, e4z _ N hN, R, yp, yv, yt, yk⟩
  | false :: a, [], false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x false a hp
    let x1 := upd x p a
    have hv1 : x1 v = [] := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_nil xs q (o + 2) v (o + 8) (o + 10) (o + 12) he.i2 x1 hv1
    let x2 := x1
    have hp2 : x2 p = a := hp1
    have hv2 : x2 v = [] := hv1
    have ht2 : x2 t = acc := ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h _ => k1 r h
    have s3 := irun1_push xs q (o + 8) t false he.i8 x2
    have s4 := irun1_jmp xs q (o + 9) o he.i9 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = [] := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a [] false (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4n a.length 0 N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | false :: a, false :: b, false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x false a hp
    let x1 := upd x p a
    have hv1 : x1 v = false :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 2) v (o + 8) (o + 10) (o + 12) he.i2 x1 false b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 10) t false he.i10 x2
    have s4 := irun1_jmp xs q (o + 11) o he.i11 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b false (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | false :: a, true :: b, false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x false a hp
    let x1 := upd x p a
    have hv1 : x1 v = true :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 2) v (o + 8) (o + 10) (o + 12) he.i2 x1 true b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 12) t true he.i12 x2
    have s4 := irun1_jmp xs q (o + 13) o he.i13 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: a, [], false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x true a hp
    let x1 := upd x p a
    have hv1 : x1 v = [] := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_nil xs q (o + 3) v (o + 14) (o + 16) (o + 18) he.i3 x1 hv1
    let x2 := x1
    have hp2 : x2 p = a := hp1
    have hv2 : x2 v = [] := hv1
    have ht2 : x2 t = acc := ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h _ => k1 r h
    have s3 := irun1_push xs q (o + 14) t true he.i14 x2
    have s4 := irun1_jmp xs q (o + 15) o he.i15 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = [] := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a [] false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4n a.length 0 N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: a, false :: b, false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x true a hp
    let x1 := upd x p a
    have hv1 : x1 v = false :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 3) v (o + 14) (o + 16) (o + 18) he.i3 x1 false b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 16) t true he.i16 x2
    have s4 := irun1_jmp xs q (o + 17) o he.i17 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: a, true :: b, false, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt false o) p (o + 1) (o + 2) (o + 3) he.i0 x true a hp
    let x1 := upd x p a
    have hv1 : x1 v = true :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 3) v (o + 14) (o + 16) (o + 18) he.i3 x1 true b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 18) t false he.i18 x2
    have s4 := irun1_jmp xs q (o + 19) (o + 20) he.i19 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt false o) x (sAt true o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b true (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | false :: a, [], true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x false a hp
    let x1 := upd x p a
    have hv1 : x1 v = [] := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_nil xs q (o + 22) v (o + 28) (o + 30) (o + 32) he.i22 x1 hv1
    let x2 := x1
    have hp2 : x2 p = a := hp1
    have hv2 : x2 v = [] := hv1
    have ht2 : x2 t = acc := ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h _ => k1 r h
    have s3 := irun1_push xs q (o + 28) t true he.i28 x2
    have s4 := irun1_jmp xs q (o + 29) o he.i29 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = [] := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a [] false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4n a.length 0 N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | false :: a, false :: b, true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x false a hp
    let x1 := upd x p a
    have hv1 : x1 v = false :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 22) v (o + 28) (o + 30) (o + 32) he.i22 x1 false b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 30) t true he.i30 x2
    have s4 := irun1_jmp xs q (o + 31) o he.i31 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt false o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b false (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | false :: a, true :: b, true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x false a hp
    let x1 := upd x p a
    have hv1 : x1 v = true :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 22) v (o + 28) (o + 30) (o + 32) he.i22 x1 true b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 32) t false he.i32 x2
    have s4 := irun1_jmp xs q (o + 33) (o + 20) he.i33 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt true o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b true (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: a, [], true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x true a hp
    let x1 := upd x p a
    have hv1 : x1 v = [] := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_nil xs q (o + 23) v (o + 34) (o + 36) (o + 38) he.i23 x1 hv1
    let x2 := x1
    have hp2 : x2 p = a := hp1
    have hv2 : x2 v = [] := hv1
    have ht2 : x2 t = acc := ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h _ => k1 r h
    have s3 := irun1_push xs q (o + 34) t false he.i34 x2
    have s4 := irun1_jmp xs q (o + 35) (o + 20) he.i35 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = [] := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt true o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a [] true (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4n a.length 0 N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: a, false :: b, true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x true a hp
    let x1 := upd x p a
    have hv1 : x1 v = false :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 23) v (o + 34) (o + 36) (o + 38) he.i23 x1 false b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 36) t false he.i36 x2
    have s4 := irun1_jmp xs q (o + 37) (o + 20) he.i37 (upd x2 t (false :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (false :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = false :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt true o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b true (false :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
  | true :: a, true :: b, true, acc, x, hp, hv, ht => by
    have s1 := irun1_pop_cons xs q (sAt true o) p (o + 21) (o + 22) (o + 23) he.i20 x true a hp
    let x1 := upd x p a
    have hv1 : x1 v = true :: b := by show upd x p a v = _; rw [upd_other x p v a hvp]; try exact hv
    have ht1 : x1 t = acc := by show upd x p a t = _; rw [upd_other x p t a htp]; try exact ht
    have hp1 : x1 p = a := upd_same x p a
    have k1 : forall r, Nat.beq r p = false -> x1 r = x r := fun r h => upd_other x p r a h
    have s2 := irun1_pop_cons xs q (o + 23) v (o + 34) (o + 36) (o + 38) he.i23 x1 true b hv1
    let x2 := upd x1 v b
    have hp2 : x2 p = a := by show upd x1 v b p = _; rw [upd_other x1 v p b hpv]; try exact hp1
    have hv2 : x2 v = b := upd_same x1 v b
    have ht2 : x2 t = acc := by show upd x1 v b t = _; rw [upd_other x1 v t b htv]; try exact ht1
    have k2 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> x2 r = x r := fun r h1 h2 => by
      show upd x1 v b r = _; rw [upd_other x1 v r b h2]; try exact k1 r h1
    have s3 := irun1_push xs q (o + 38) t true he.i38 x2
    have s4 := irun1_jmp xs q (o + 39) (o + 20) he.i39 (upd x2 t (true :: x2 t))
    rw [ht2] at s3 s4
    let x3 := upd x2 t (true :: acc)
    have hp3 : x3 p = a := by show upd x2 t _ p = _; rw [upd_other x2 t p _ hpt]; try exact hp2
    have hv3 : x3 v = b := by show upd x2 t _ v = _; rw [upd_other x2 t v _ hvt]; try exact hv2
    have ht3 : x3 t = true :: acc := upd_same x2 t _
    have k3 : forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> x3 r = x r :=
      fun r h1 h2 h3 => by show upd x2 t _ r = _; rw [upd_other x2 t r _ h3]; try exact k2 r h1 h2
    have R4 : IRuns xs q 4 (sAt true o) x (sAt true o) x3 :=
      iruns_seq xs q 1 3 _ _ _ _ _ _ s1 (iruns_seq xs q 1 2 _ _ _ _ _ _ s2 (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 s4))
    obtain ⟨N, y, hN, R, yp, yv, yt, yk⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b true (true :: acc) x3 hp3 hv3 ht3
    exact ⟨4 + N, y, e4c a.length b.length N hN, iruns_seq xs q 4 N _ _ _ _ _ _ R4 R, yp, yv, yt,
      fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩

/-- The adder: p becomes the binary sum of p and v; v and t end empty. -/
theorem add_run (xs : List (List Bool)) (q : List IIns) (o p v t e : Nat) (he : AddAtB q o p v t e)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false)
    (a b : List Bool) (x : Nat -> List Bool) (hp : x p = a) (hv : x v = b) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 4 * (a.length + b.length) + 4 + (3 * (addL false a b).length + 1) /\
      IRuns xs q N o x e y /\ y p = addL false a b /\ y v = [] /\ y t = [] /\
      forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, h1, R1, p1, v1, t1, k1⟩ := add_loop xs q o p v t e he hpv hvp hpt htp hvt htv a b false [] x hp hv ht
  obtain ⟨N2, y, h2, R2, yt, yp, yk⟩ := r1_run xs q (o + 43) p t e he.r1 hpt htp (rA (addL false a b) []) [] y1 t1 p1
  rw [len_rA] at h2
  refine ⟨N1 + N2, y, Nat.add_le_add h1 h2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, ?_, yt, ?_⟩
  · rw [yp, rA_rA]; exact app_nil2 _
  · rw [yk v hvp hvt]; exact v1
  · intro r h1' h2' h3'
    rw [yk r h1' h3']; exact k1 r h1' h2' h3'

end Found.Pnp1302

#print axioms Found.Pnp1302.binV_addC
#print axioms Found.Pnp1302.binV_addL
#print axioms Found.Pnp1302.e4b
#print axioms Found.Pnp1302.add_loopE
#print axioms Found.Pnp1302.e4n
#print axioms Found.Pnp1302.e4c
#print axioms Found.Pnp1302.e4z
#print axioms Found.Pnp1302.add_loop
#print axioms Found.Pnp1302.add_run

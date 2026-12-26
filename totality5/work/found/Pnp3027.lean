/-
  T330 piece 3027. found/Pnp3027 -- chain 3, step C3-7 s4 (TLA3): from the formula bit code to the token list.
  The bit code encA (Pnp821) is read left to right by a finite-state tokenizer with one counter: after any complete
  formula or complete child list the next bit is always a list bit (0 empty list, 1 one more child), so the states are
  formula tag (F), its second and third tag bits, a unary variable index, a unary modulus, and list position (L).
  Each emitted token is put in front of the output, and the output after a formula f is exactly tkA f acc of
  Pnp3023 (scan_enc), the list the stack fold runs on. So tkA f [] is computed from encA f [] by one left fold.
    * St, stB, scanB, scan_un4, scan_un5, scan_enc, scan_encL, scan_top.
  CIC dependence: none.
-/
import found.Pnp3023
import found.Pnp821
namespace Found.Pnp3027
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp760 (unA)
open Found.Pnp821 (encA encAL)
open Found.Pnp3023 (tkA tkAL)

/-- tokenizer state: (control state, counter, output). Control: 0 F, 1 after 0, 2 after 1, 3 after 10, 4 variable
index, 5 modulus, 6 list position, 7 and above: error (stays). -/
abbrev St : Type := Nat × Nat × List (Nat × Nat)

/-- one bit. -/
def stB : St -> Bool -> St
  | (0, c, o), false => (1, c, o)
  | (0, c, o), true => (2, c, o)
  | (1, _, o), false => (4, 0, o)
  | (1, _, o), true => (0, 0, (1, 0) :: o)
  | (2, _, o), false => (3, 0, o)
  | (2, _, o), true => (5, 0, o)
  | (3, _, o), false => (6, 0, (2, 0) :: o)
  | (3, _, o), true => (6, 0, (3, 0) :: o)
  | (4, c, o), true => (4, c + 1, o)
  | (4, c, o), false => (6, 0, (0, c) :: o)
  | (5, c, o), true => (5, c + 1, o)
  | (5, c, o), false => (6, 0, (4, c) :: o)
  | (6, _, o), false => (6, 0, (5, 0) :: o)
  | (6, _, o), true => (0, 0, (6, 0) :: o)
  | (k + 7, c, o), _ => (k + 7, c, o)

/-- the left fold over the bits. -/
def scanB : St -> List Bool -> St
  | s, [] => s
  | s, b :: bs => scanB (stB s b) bs

theorem scan_un4 (o : List (Nat × Nat)) (r : List Bool) : forall i c : Nat,
    scanB (4, c, o) (unA i r) = scanB (6, 0, (0, c + i) :: o) r
  | 0, _ => rfl
  | i + 1, c => by
    show scanB (4, c + 1, o) (unA i r) = _
    rw [scan_un4 o r i (c + 1), Nat.add_assoc, Nat.add_comm 1 i]

theorem scan_un5 (o : List (Nat × Nat)) (r : List Bool) : forall i c : Nat,
    scanB (5, c, o) (unA i r) = scanB (6, 0, (4, c + i) :: o) r
  | 0, _ => rfl
  | i + 1, c => by
    show scanB (5, c + 1, o) (unA i r) = _
    rw [scan_un5 o r i (c + 1), Nat.add_assoc, Nat.add_comm 1 i]

mutual
/-- **a formula: from state F to list position, its tokens put on the output.** -/
theorem scan_enc : forall (f : AF) (r : List Bool) (o : List (Nat × Nat)),
    scanB (0, 0, o) (encA f r) = scanB (6, 0, tkA f o) r
  | .var i, r, o => by
    show scanB (4, 0, o) (unA i r) = _
    rw [scan_un4 o r i 0, Nat.zero_add]; rfl
  | .neg f, r, o => by
    show scanB (0, 0, (1, 0) :: o) (encA f r) = _
    rw [scan_enc f r]; rfl
  | .andG l, r, o => by
    show scanB (6, 0, (2, 0) :: o) (encAL l r) = _
    rw [scan_encL l r]; rfl
  | .orG l, r, o => by
    show scanB (6, 0, (3, 0) :: o) (encAL l r) = _
    rw [scan_encL l r]; rfl
  | .modG m l, r, o => by
    show scanB (5, 0, o) (unA m (encAL l r)) = _
    rw [scan_un5 o _ m 0, Nat.zero_add]
    show scanB (6, 0, (4, m) :: o) (encAL l r) = _
    rw [scan_encL l r]; rfl
/-- a child list: from list position back to list position. -/
theorem scan_encL : forall (l : AFL) (r : List Bool) (o : List (Nat × Nat)),
    scanB (6, 0, o) (encAL l r) = scanB (6, 0, tkAL l o) r
  | .nil, _, _ => rfl
  | .cons f l, r, o => by
    show scanB (0, 0, (6, 0) :: o) (encA f (encAL l r)) = _
    rw [scan_enc f (encAL l r), scan_encL l r]; rfl
end

/-- **the whole code of a formula gives its token list.** -/
theorem scan_top (f : AF) : scanB (0, 0, []) (encA f []) = (6, 0, tkA f []) := by
  rw [scan_enc]; rfl

end Found.Pnp3027

#print axioms Found.Pnp3027.scan_un4
#print axioms Found.Pnp3027.scan_un5
#print axioms Found.Pnp3027.scan_enc
#print axioms Found.Pnp3027.scan_encL
#print axioms Found.Pnp3027.scan_top

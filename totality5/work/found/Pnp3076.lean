/-
  T330 piece 3076. found/Pnp3076 -- H67 route (i), MagU piece MU3c-13a: decoding a value code.
  unV n z reads a VL tree back from its bit code with fuel n (a pair whose first part is empty is nil, otherwise the
  two parts are decoded), and unV n (cV v) = v whenever the code has length at most n (unV_cV). dec t turns a VL tree
  into a value of type t, and dec t (vc t y) = y (dec_vc). So decC t z = dec t (unV |z| z) recovers y from
  cV (vc t y) (decC_ok). This gives the loop of Pnp3069 a value-level current point ya s = decC (ptOf s) for each state.
    * unV, unV_cV, dflt, decN, decB, decL, decP, dec, dec_vc, decC, decC_ok.
  CIC dependence: none.
-/
import found.Pnp2968
import found.Owf140
import found.Pnp2965
import lib.Semi
namespace Found.Pnp3076
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf140 (enc_len)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL cV_pos)
open Found.Pnp2968

/-- decode a VL tree with fuel n. -/
def unV : Nat -> List Bool -> V
  | 0, _ => .nil
  | n + 1, z => match fE z with
    | [] => .nil
    | _ :: _ => .cons (unV n (fE z)) (unV n (sE z))

theorem e_len (x y : Nat) : x + x + 2 + y = Nat.succ (x + x + 1 + y) := by lib_nat
theorem e_x (x y : Nat) : x + x + 1 + y = x + (x + 1 + y) := by lib_nat

theorem cV_cons : forall v : V, Exists (fun c : Bool => Exists (fun l : List Bool => cV v = c :: l))
  | .nil => Exists.intro true (Exists.intro _ rfl)
  | .cons a b => by
    show Exists (fun c : Bool => Exists (fun l : List Bool => enc (cV a) (cV b) = c :: l))
    have h := cV_pos a
    cases ha : cV a with
    | nil => rw [ha] at h; exact absurd h (Nat.lt_irrefl 0)
    | cons c l => exact Exists.intro false (Exists.intro _ rfl)

/-- **decoding the code of a tree gives the tree back.** -/
theorem unV_cV : forall (v : V) (n : Nat), (cV v).length <= n -> unV n (cV v) = v
  | .nil, 0, _ => rfl
  | .nil, n + 1, _ => by
    show (match fE NIL with | [] => V.nil | _ :: _ => V.cons (unV n (fE NIL)) (unV n (sE NIL))) = V.nil
    rw [show fE NIL = [] from fE_enc [] []]
  | .cons a b, 0, h => absurd h (Nat.not_succ_le_zero _ ∘ fun q => Nat.le_trans (cV_pos (.cons a b)) q)
  | .cons a b, n + 1, h => by
    have hl : (cV a).length + (cV a).length + 2 + (cV b).length <= n + 1 := (enc_len (cV a) (cV b)).symm ▸ h
    rw [e_len] at hl
    have hm := Nat.le_of_succ_le_succ hl
    have ha : (cV a).length <= n := Nat.le_trans (by rw [e_x]; exact Nat.le_add_right _ _) hm
    have hb : (cV b).length <= n := Nat.le_trans (Nat.le_add_left _ _) hm
    have fa : fE (cV (.cons a b)) = cV a := fE_enc (cV a) (cV b)
    have sb : sE (cV (.cons a b)) = cV b := sE_enc (cV a) (cV b)
    show (match fE (cV (.cons a b)) with
      | [] => V.nil | _ :: _ => V.cons (unV n (fE (cV (.cons a b)))) (unV n (sE (cV (.cons a b))))) = _
    rw [fa, sb]
    match cV_cons a with
    | Exists.intro c (Exists.intro l hc) =>
      have q : (match cV a with | [] => V.nil | _ :: _ => V.cons (unV n (cV a)) (unV n (cV b))) =
          V.cons (unV n (cV a)) (unV n (cV b)) := by rw [hc]
      rw [q, unV_cV a n ha, unV_cV b n hb]

/-- a default value of each type. -/
def dflt : (t : Ty) -> Ty.D t
  | .nat => (0 : Nat)
  | .bool => false
  | .list _ => ([] : List _)
  | .prod a b => (dflt a, dflt b)

def decN : V -> Nat
  | .nil => 0
  | .cons _ r => decN r + 1

def decB : V -> Bool
  | .nil => false
  | .cons _ _ => true

def decL {A : Type} (f : V -> A) : V -> List A
  | .nil => []
  | .cons h r => f h :: decL f r

def decP {A B : Type} (f : V -> A) (g : V -> B) (d : A × B) : V -> A × B
  | .nil => d
  | .cons x y => (f x, g y)

/-- decode a tree as a value of type t. -/
def dec : (t : Ty) -> V -> Ty.D t
  | .nat, v => decN v
  | .bool, v => decB v
  | .list t, v => decL (dec t) v
  | .prod a b, v => decP (dec a) (dec b) (dflt a, dflt b) v

theorem decN_vc : forall i : Nat, decN (vcN i) = i
  | 0 => rfl
  | i + 1 => congrArg Nat.succ (decN_vc i)

theorem decL_vc {A : Type} (f : V -> A) (g : A -> V) (h : forall x, f (g x) = x) : forall l : List A,
    decL f (vcL g l) = l
  | [] => rfl
  | x :: l => by
    show f (g x) :: decL f (vcL g l) = x :: l
    rw [h x, decL_vc f g h l]

/-- **decoding the code of a value gives the value back.** -/
theorem dec_vc : forall (t : Ty) (y : Ty.D t), dec t (vc t y) = y
  | .nat, i => decN_vc i
  | .bool, false => rfl
  | .bool, true => rfl
  | .list t, l => decL_vc (dec t) (vc t) (dec_vc t) l
  | .prod a b, p => by
    show (dec a (vc a p.1), dec b (vc b p.2)) = p
    rw [dec_vc a p.1, dec_vc b p.2]
    rfl

/-- decode a value from its bit code. -/
def decC (t : Ty) (z : List Bool) : Ty.D t := dec t (unV z.length z)

/-- **decC inverts the bit code of a value.** -/
theorem decC_ok (t : Ty) (y : Ty.D t) : decC t (cV (vc t y)) = y := by
  show dec t (unV (cV (vc t y)).length (cV (vc t y))) = y
  rw [unV_cV (vc t y) _ (Nat.le_refl _)]
  exact dec_vc t y

end Found.Pnp3076

#print axioms Found.Pnp3076.e_len
#print axioms Found.Pnp3076.e_x
#print axioms Found.Pnp3076.cV_cons
#print axioms Found.Pnp3076.unV_cV
#print axioms Found.Pnp3076.decN_vc
#print axioms Found.Pnp3076.decL_vc
#print axioms Found.Pnp3076.dec_vc
#print axioms Found.Pnp3076.decC_ok

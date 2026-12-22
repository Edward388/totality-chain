/-
  T330 piece 2597. found/Pnp2597 -- W53 correction, piece R1': AND over any descending index list as a XOR of
  MOD_3 gates.
  Pnp2593 wrote AND of the first k + 1 inputs as the XOR of 2^k MOD_3 gates. The IKK construction (arXiv:2106.02947,
  Prop. 3.1; original checked) needs this for every monomial, i.e. for an arbitrary index set S. Here S is a list with
  strictly decreasing entries (Desc; the lists of Pnp2595.sub are of this form), the coefficient vectors bvL S give 1 to
  the last entry and 1 or 2 to each other entry, and sS b y S = sum over i in S of b_i [y_i]. Then the XOR over bvL S
  of [sS b y S not 0 mod 3] is AND over S of y (and_xorL); there are 2^{|S|-1} gates (len_bvL).
    * setF, bvL, sS, Desc, AllLt, allLt_mono, allLt_desc, sS_set, sS_head, S3L, d_andL, and_xorL, len_bvL.
  CIC dependence: none.
-/
import found.Pnp2595
namespace Found.Pnp2597
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2593 (xorB xorB_app xorB_map xorB_congr xorB_xor f3 f3_split sh11 sh21 sh12 sh22 len_map' len_app')
open Found.Pnp2595 (andL)

def setF (i v : Nat) (b : Nat -> Nat) : Nat -> Nat := fun j => cond (Nat.beq j i) v (b j)

def bvL : List Nat -> List (Nat -> Nat)
  | [] => [fun _ => 0]
  | [i] => [setF i 1 (fun _ => 0)]
  | i :: j :: S => (bvL (j :: S)).map (setF i 1) ++ (bvL (j :: S)).map (setF i 2)

def sS (b : Nat -> Nat) (y : Nat -> Bool) : List Nat -> Nat
  | [] => 0
  | i :: S => cond (y i) (b i) 0 + sS b y S

def Desc : List Nat -> Prop
  | [] => True
  | [_] => True
  | i :: j :: S => j < i /\ Desc (j :: S)

def AllLt (i : Nat) : List Nat -> Prop
  | [] => True
  | j :: S => j < i /\ AllLt i S

theorem allLt_mono (i i' : Nat) (h : i ≤ i') : forall S, AllLt i S -> AllLt i' S
  | [], _ => trivial
  | _ :: S, hS => ⟨Nat.lt_of_lt_of_le hS.1 h, allLt_mono i i' h S hS.2⟩

theorem allLt_desc : forall (i : Nat) (S : List Nat), Desc (i :: S) -> AllLt i S
  | _, [], _ => trivial
  | i, j :: S, h => ⟨h.1, allLt_mono j i (Nat.le_of_lt h.1) S (allLt_desc j S h.2)⟩

theorem sS_set (i v : Nat) (b : Nat -> Nat) (y : Nat -> Bool) : forall S, AllLt i S -> sS (setF i v b) y S = sS b y S
  | [], _ => rfl
  | j :: S, h => by
    show cond (y j) (cond (Nat.beq j i) v (b j)) 0 + sS (setF i v b) y S = cond (y j) (b j) 0 + sS b y S
    rw [Found.Pnp2587.beq_ne' (Nat.ne_of_lt h.1), sS_set i v b y S h.2]; rfl

theorem sS_head (i v : Nat) (b : Nat -> Nat) (y : Nat -> Bool) (S : List Nat) (h : AllLt i S) :
    sS (setF i v b) y (i :: S) = sS b y S + cond (y i) v 0 := by
  show cond (y i) (cond (Nat.beq i i) v (b i)) 0 + sS (setF i v b) y S = _
  rw [Found.Pnp2565.beq_self, sS_set i v b y S h, Nat.add_comm]; rfl

def S3L (y : Nat -> Bool) (S : List Nat) (r : Nat) : Bool := xorB (fun b => Nat.beq (md 3 (sS b y S)) r) (bvL S)

/-- **The XOR of the [sum = 1] and [sum = 2] patterns is AND over S.** -/
theorem d_andL (y : Nat -> Bool) : forall (i : Nat) (S : List Nat), Desc (i :: S) ->
    xor (S3L y (i :: S) 1) (S3L y (i :: S) 2) = andL y (i :: S)
  | i, [], _ => by
    show xor (xor (Nat.beq (md 3 (cond (y i) (cond (Nat.beq i i) 1 0) 0 + 0)) 1) false)
      (xor (Nat.beq (md 3 (cond (y i) (cond (Nat.beq i i) 1 0) 0 + 0)) 2) false) = (y i && true)
    rw [Found.Pnp2565.beq_self]; cases y i <;> rfl
  | i, j :: S, h => by
    have hA := allLt_desc i (j :: S) h
    have ih := d_andL y j S h.2
    have e : forall r v, xorB (fun b => Nat.beq (md 3 (sS b y (i :: j :: S))) r) ((bvL (j :: S)).map (setF i v)) =
        xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + cond (y i) v 0)) r) (bvL (j :: S)) := fun r v => by
      rw [xorB_map]
      exact xorB_congr _ _ (fun b => by rw [sS_head i v b y (j :: S) hA]) _
    have u : forall r, S3L y (i :: j :: S) r =
        xor (xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + cond (y i) 1 0)) r) (bvL (j :: S)))
          (xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + cond (y i) 2 0)) r) (bvL (j :: S))) := fun r => by
      show xorB _ ((bvL (j :: S)).map (setF i 1) ++ (bvL (j :: S)).map (setF i 2)) = _
      rw [xorB_app, e r 1, e r 2]
    rw [u 1, u 2]
    show _ = (y i && andL y (j :: S))
    cases hy : y i with
    | false =>
      show xor (xor (S3L y (j :: S) 1) (S3L y (j :: S) 1)) (xor (S3L y (j :: S) 2) (S3L y (j :: S) 2)) = false
      cases S3L y (j :: S) 1 <;> cases S3L y (j :: S) 2 <;> rfl
    | true =>
      show xor (xor (xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + 1)) 1) _) (xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + 2)) 1) _))
        (xor (xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + 1)) 2) _) (xorB (fun b => Nat.beq (md 3 (sS b y (j :: S) + 2)) 2) _)) = (true && andL y (j :: S))
      rw [xorB_congr _ (fun b => Nat.beq (md 3 (sS b y (j :: S))) 0) (fun b => sh11 _) _,
        xorB_congr _ (fun b => Nat.beq (md 3 (sS b y (j :: S))) 2) (fun b => sh21 _) _,
        xorB_congr _ (fun b => Nat.beq (md 3 (sS b y (j :: S))) 1) (fun b => sh12 _) _,
        xorB_congr _ (fun b => Nat.beq (md 3 (sS b y (j :: S))) 0) (fun b => sh22 _) _, <- ih]
      show xor (xor _ (S3L y (j :: S) 2)) (xor (S3L y (j :: S) 1) _) = (true && xor (S3L y (j :: S) 1) (S3L y (j :: S) 2))
      generalize xorB (fun b => Nat.beq (md 3 (sS b y (j :: S))) 0) (bvL (j :: S)) = A0
      cases A0 <;> cases S3L y (j :: S) 1 <;> cases S3L y (j :: S) 2 <;> rfl

/-- **AND over a descending index list is the XOR of the MOD_3 gates over bvL.** -/
theorem and_xorL (y : Nat -> Bool) (i : Nat) (S : List Nat) (h : Desc (i :: S)) :
    xorB (fun b => f3 (sS b y (i :: S))) (bvL (i :: S)) = andL y (i :: S) := by
  rw [xorB_congr _ _ (fun b => f3_split (sS b y (i :: S))) _, xorB_xor]
  exact d_andL y i S h

theorem len_bvL : forall (i : Nat) (S : List Nat), (bvL (i :: S)).length = 2 ^ S.length
  | _, [] => rfl
  | i, j :: S => by
    show ((bvL (j :: S)).map (setF i 1) ++ (bvL (j :: S)).map (setF i 2)).length = 2 ^ (S.length + 1)
    rw [len_app', len_map', len_map', len_bvL j S, Nat.pow_succ]; lib_nat

end Found.Pnp2597

#print axioms Found.Pnp2597.allLt_mono
#print axioms Found.Pnp2597.allLt_desc
#print axioms Found.Pnp2597.sS_set
#print axioms Found.Pnp2597.sS_head
#print axioms Found.Pnp2597.d_andL
#print axioms Found.Pnp2597.and_xorL
#print axioms Found.Pnp2597.len_bvL

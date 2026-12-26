/-
  T330 piece 2891. found/Pnp2891 -- cell 3, step C2b-3f-1: the register pass computes the zeta round on numbers.
  A word a (most significant bit first) has the value wordVal a = val of its reverse (Pnp2873.val, least significant
  bit first); a word of w bits has value below 2^w (val_lt). If two words of the same width have a sum below 2^w
  the adder has no carry out (no_carry) and the sum word sumW a b has value wordVal a + wordVal b (val_sumW). With
  the blocks of a table read as lists of values (mapT), the list pass of Pnp2890 is the zeta round of Pnp2875 as long
  as every pairwise sum fits (pass_round, under FitsT).
    * wordVal, val_lt, no_carry, val_sumW, mapV, mapT, FitsB, FitsT, mapV_app, mapV_sum, pass_round.
  CIC dependence: none.
-/
import found.Pnp2890
import found.Pnp2873
import found.Pnp2875
namespace Found.Pnp2891
set_option autoImplicit false
open Found.Pnp20 (revApp)
open Found.Pnp2883 (revApp_twice len_revApp)
open Found.Pnp2872 (addBits)
open Found.Pnp2873 (bv val cOut add_val add_exact pow_succ2)
open Found.Pnp2874 (zipAdd)
open Found.Pnp2875 (round passB grp)
open Found.Pnp2885 (sumW sumL)
open Found.Pnp2889 (passBL)

def wordVal (a : List Bool) : Nat := val (revApp a [])

theorem bv_le : forall (b : Bool), bv b <= 1
  | false => Nat.zero_le 1
  | true => Nat.le_refl 1

theorem val_lt : forall (l : List Bool), val l < 2 ^ l.length
  | [] => Nat.lt_succ_self 0
  | b :: l => by
    show bv b + 2 * val l < 2 ^ (l.length + 1)
    rw [pow_succ2]
    have h := val_lt l
    have h1 : 2 * val l + 2 <= 2 * 2 ^ l.length := by
      have : 2 * (val l + 1) <= 2 * 2 ^ l.length := Nat.mul_le_mul_left 2 h
      rw [Nat.left_distrib, Nat.mul_one] at this
      exact this
    have h2 : bv b + 2 * val l < 2 * val l + 2 := by
      rw [Nat.add_comm (bv b)]
      exact Nat.add_lt_add_left (Nat.lt_succ_of_le (bv_le b)) _
    exact Nat.lt_of_lt_of_le h2 h1

theorem no_carry (as bs : List Bool) (h : as.length = bs.length) (hs : val as + val bs < 2 ^ as.length) :
    cOut false as bs = false := by
  have e := add_val as bs false h
  cases hc : cOut false as bs with
  | false => rfl
  | true =>
    rw [hc] at e
    have e2 : val (addBits false as bs) + 2 ^ as.length * 1 = val as + val bs := e
    rw [Nat.mul_one] at e2
    have : 2 ^ as.length <= val as + val bs := by rw [← e2]; exact Nat.le_add_left _ _
    exact absurd hs (Nat.not_lt_of_le this)

/-- **The sum word has the sum value when it fits.** -/
theorem val_sumW (a b : List Bool) (h : a.length = b.length) (hs : wordVal a + wordVal b < 2 ^ a.length) :
    wordVal (sumW a b) = wordVal a + wordVal b := by
  have la : (revApp a []).length = a.length := len_revApp a []
  have lb : (revApp b []).length = b.length := len_revApp b []
  have hl : (revApp a []).length = (revApp b []).length := la.trans (h.trans lb.symm)
  have hs' : val (revApp a []) + val (revApp b []) < 2 ^ (revApp a []).length := by rw [la]; exact hs
  show val (revApp (revApp (addBits false (revApp a []) (revApp b [])) []) []) = _
  rw [revApp_twice, add_exact _ _ false hl (no_carry _ _ hl hs')]
  rfl

def mapV : List (List Bool) -> List Nat
  | [] => []
  | a :: as => wordVal a :: mapV as

def mapT : List (List (List Bool)) -> List (List Nat)
  | [] => []
  | c :: cs => mapV c :: mapT cs

def FitsB : List (List Bool) -> List (List Bool) -> Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: as, b :: bs => a.length = b.length /\ wordVal a + wordVal b < 2 ^ a.length /\ FitsB as bs

def FitsT : List (List (List Bool)) -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => FitsB a b /\ FitsT rest

theorem mapV_app : forall (A S : List (List Bool)), mapV (A ++ S) = mapV A ++ mapV S
  | [], _ => rfl
  | a :: A, S => congrArg (List.cons (wordVal a)) (mapV_app A S)

theorem mapV_sum : forall (A B : List (List Bool)), FitsB A B -> mapV (sumL A B) = zipAdd (mapV A) (mapV B)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: A, b :: B, h => by
    show wordVal (sumW a b) :: mapV (sumL A B) = (wordVal a + wordVal b) :: zipAdd (mapV A) (mapV B)
    rw [val_sumW a b h.1 h.2.1, mapV_sum A B h.2.2]

/-- **The register pass is the zeta round on values.** -/
theorem pass_round : forall (bl : List (List (List Bool))), FitsT bl -> mapT (passBL bl) = round (mapT bl)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    show mapV (a ++ sumL a b) :: mapT (passBL rest) = (mapV a ++ zipAdd (mapV a) (mapV b)) :: round (mapT rest)
    rw [mapV_app, mapV_sum a b h.1, pass_round rest h.2]

end Found.Pnp2891

#print axioms Found.Pnp2891.bv_le
#print axioms Found.Pnp2891.val_lt
#print axioms Found.Pnp2891.no_carry
#print axioms Found.Pnp2891.val_sumW
#print axioms Found.Pnp2891.mapV_app
#print axioms Found.Pnp2891.mapV_sum
#print axioms Found.Pnp2891.pass_round

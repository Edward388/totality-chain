/-
  bsd/SqUniqueL.lean — T39 (goal G289f, tool): square classes over an arbitrary list of primes.
  A class is a sign bit s and a bit list bs over a list ps of primes, value (−1)^s · Π p^b.  If a Boolean
  certificate chkL ps (run over all 2^(k+1) bit vectors) holds, then only the trivial class is an integer square,
  so classes are determined by their bits — the n-free form of bsd/SqUnique.cls_sq (which fixes ps = [2, 3, 73, 97]).
    prodL, clsL        the value of a class
    allBits, allBits_app   enumeration of bit lists of a given length
    chkL               certificate: trivial, negative, or a non-square modulo some q ≤ 61
    cls_sqL            chkL ps = true, clsL s ps bs = m²  ⇒  s = false ∧ every bit false
  Lean 4 core plus bsd/SqUnique.
-/
import bsd.SqUnique

namespace SqUniqueL
open SqClass

def prodL : List Nat → List Bool → Int
  | p :: ps, b :: bs => fb (Int.ofNat p) b * prodL ps bs
  | [], _ => 1
  | _ :: _, [] => 1

def clsL (s : Bool) (ps : List Nat) (bs : List Bool) : Int := fb (-1) s * prodL ps bs

def allF : List Bool → Bool
  | [] => true
  | b :: l => !b && allF l

def allBits : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | k + 1, f => allBits k (fun l => f (true :: l)) && allBits k (fun l => f (false :: l))

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem or_cases : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

theorem allBits_app : ∀ (k : Nat) (f : List Bool → Bool), allBits k f = true →
    ∀ l : List Bool, l.length = k → f l = true
  | 0, _, h, [], _ => h
  | 0, _, _, _ :: _, hl => Nat.noConfusion hl
  | _ + 1, _, _, [], hl => Nat.noConfusion hl
  | k + 1, f, h, true :: l, hl => allBits_app k (fun l => f (true :: l)) (and_l h) l (Nat.succ.inj hl)
  | k + 1, f, h, false :: l, hl => allBits_app k (fun l => f (false :: l)) (and_r h) l (Nat.succ.inj hl)

/-- the value is negative, or a non-square modulo some q -/
def nonSq : Int → Bool
  | Int.ofNat N => SqUnique.okNonSq N
  | Int.negSucc _ => true

def good (ps : List Nat) (s : Bool) (bs : List Bool) : Bool := (!s && allF bs) || nonSq (clsL s ps bs)

/-- the certificate for a list of primes -/
def chkL (ps : List Nat) : Bool := good ps true [] && allBits ps.length (good ps true)
  && allBits ps.length (good ps false)

theorem nonSq_ne : ∀ (T : Int), nonSq T = true → ∀ m : Int, T ≠ m * m
  | Int.ofNat _, h, m => SqUnique.ne_sq_pos rfl h m
  | Int.negSucc _, _, m => SqUnique.ne_sq_neg rfl m

/-- **Only the trivial class is a square** (for any list of primes with a certificate). -/
theorem cls_sqL (ps : List Nat) (hc : chkL ps = true) (s : Bool) (bs : List Bool) (hl : bs.length = ps.length)
    (m : Int) (h : clsL s ps bs = m * m) : s = false ∧ allF bs = true := by
  have hg : good ps s bs = true := by
    cases s with
    | true => exact allBits_app _ _ (and_r (and_l hc)) bs hl
    | false => exact allBits_app _ _ (and_r hc) bs hl
  rcases or_cases hg with ht | hn
  · cases s with
    | true => exact Bool.noConfusion ht
    | false => exact ⟨rfl, ht⟩
  · exact absurd h (nonSq_ne _ hn m)

/-- the list of bsd/SqUnique -/
theorem chk_42486 : chkL [2, 3, 73, 97] = true := rfl

end SqUniqueL

#print axioms SqUniqueL.and_l
#print axioms SqUniqueL.and_r
#print axioms SqUniqueL.or_cases
#print axioms SqUniqueL.allBits_app
#print axioms SqUniqueL.nonSq_ne
#print axioms SqUniqueL.cls_sqL
#print axioms SqUniqueL.chk_42486

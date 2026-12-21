/-
  lib/acc/AccMagAndPar.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, AND-of-parities): the product
  SYM∘AND circuit for AND of parities on blocks B_1 … B_k. Terms: every choice of at most one variable from each block
  (prodT); the number of true terms is Π_i (c_i + 1), c_i = |x ∩ B_i| (cnt_prodT), which is odd exactly when every c_i is
  even (ev_prod). So F v = [v odd] reads AND_i [c_i even] (andpar_sym), with Π_i (|B_i| + 1) terms (len_prodT): for two
  blocks ab + a + b + 1, the block-symmetric optimum found for (a, a), a ≥ 6, up to one term.
    evN, ev_add2, ev_mul, ev_succ                 parity by structural recursion, multiplicative
    prodS, ev_prod                                Π (c_i + 1) is odd ⇔ all c_i even
    prodT, cnt_app, cnt_cons, cnt_prodT, len_prodT, andpar_sym
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLinSize

namespace LibAccMagAndPar
open LibAccMagSymWt LibAccMagLinSize

/-- evenness by structural recursion. -/
def evN : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => evN n

theorem ev_add2 (x : Nat) : ∀ y, evN (x + 2 * y) = evN x
  | 0 => rfl
  | y + 1 => by
    have e : x + 2 * (y + 1) = (x + 2 * y) + 2 := by lib_nat
    rw [e]; exact ev_add2 x y

theorem ev_mul (b : Nat) : ∀ a, evN (a * b) = (evN a || evN b)
  | 0 => by rw [Nat.zero_mul]; rfl
  | 1 => by rw [Nat.one_mul]; rfl
  | a + 2 => by
    have e : (a + 2) * b = a * b + 2 * b := by lib_nat
    rw [e, ev_add2]; exact ev_mul b a

theorem ev_succ : ∀ c, evN (c + 1) = !evN c
  | 0 => rfl
  | 1 => rfl
  | c + 2 => ev_succ c

def prodS : List Nat → Nat
  | [] => 1
  | c :: cs => (c + 1) * prodS cs

def allEv : List Nat → Bool
  | [] => true
  | c :: cs => evN c && allEv cs

/-- **Π (c_i + 1) is odd exactly when every c_i is even.** -/
theorem ev_prod : ∀ cs, evN (prodS cs) = !allEv cs
  | [] => rfl
  | c :: cs => by
    show evN ((c + 1) * prodS cs) = !(evN c && allEv cs)
    rw [ev_mul, ev_succ, ev_prod cs]
    cases evN c <;> cases allEv cs <;> rfl

/-- choose at most one variable from each block. -/
def consAll (j : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | T :: Ts => (j :: T) :: consAll j Ts

def appL : List (List Nat) → List (List Nat) → List (List Nat)
  | [], M => M
  | T :: L, M => T :: appL L M

def pick (P : List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | j :: B => appL (consAll j P) (pick P B)

def prodT : List (List Nat) → List (List Nat)
  | [] => [[]]
  | B :: Bs => appL (prodT Bs) (pick (prodT Bs) B)

theorem cnt_app (x : Nat → Bool) : ∀ L M, andCnt x (appL L M) = andCnt x L + andCnt x M
  | [], M => (Nat.zero_add _).symm
  | T :: L, M => by
    show andCnt x (appL L M) + _ = (andCnt x L + _) + andCnt x M
    rw [cnt_app x L M]
    generalize andCnt x L = a; generalize andCnt x M = b; generalize (if allT x T = true then 1 else 0) = c
    lib_nat

theorem cnt_cons (x : Nat → Bool) (j : Nat) : ∀ P, andCnt x (consAll j P) = (if x j = true then andCnt x P else 0)
  | [] => by cases x j <;> rfl
  | T :: P => by
    show andCnt x (consAll j P) + (if (x j && allT x T) = true then 1 else 0) = _
    rw [cnt_cons x j P]
    cases x j with
    | true => rfl
    | false => rfl

theorem cnt_pick (x : Nat → Bool) (P : List (List Nat)) : ∀ B, andCnt x (pick P B) = tcount x B * andCnt x P
  | [] => (Nat.zero_mul _).symm
  | j :: B => by
    show andCnt x (appL (consAll j P) (pick P B)) = (tcount x B + (if x j = true then 1 else 0)) * andCnt x P
    rw [cnt_app, cnt_cons, cnt_pick x P B]
    cases x j with
    | true =>
      show andCnt x P + tcount x B * andCnt x P = (tcount x B + 1) * andCnt x P
      generalize andCnt x P = a; generalize tcount x B = b; lib_nat
    | false =>
      show 0 + tcount x B * andCnt x P = (tcount x B + 0) * andCnt x P
      rw [Nat.zero_add, Nat.add_zero]

def cnts (x : Nat → Bool) : List (List Nat) → List Nat
  | [] => []
  | B :: Bs => tcount x B :: cnts x Bs

/-- **The number of true product terms is Π (c_i + 1).** -/
theorem cnt_prodT (x : Nat → Bool) : ∀ Bs, andCnt x (prodT Bs) = prodS (cnts x Bs)
  | [] => rfl
  | B :: Bs => by
    show andCnt x (appL (prodT Bs) (pick (prodT Bs) B)) = (tcount x B + 1) * prodS (cnts x Bs)
    rw [cnt_app, cnt_pick, cnt_prodT x Bs]
    generalize prodS (cnts x Bs) = a; generalize tcount x B = b; lib_nat

theorem len_app : ∀ L M : List (List Nat), lenL (appL L M) = lenL L + lenL M
  | [], M => (Nat.zero_add _).symm
  | _ :: L, M => by
    show lenL (appL L M) + 1 = (lenL L + 1) + lenL M
    rw [len_app L M]; generalize lenL L = a; generalize lenL M = b; lib_nat

theorem len_cons (j : Nat) : ∀ P, lenL (consAll j P) = lenL P
  | [] => rfl
  | _ :: P => congrArg (· + 1) (len_cons j P)

theorem len_pick (P : List (List Nat)) : ∀ B, lenL (pick P B) = len B * lenL P
  | [] => (Nat.zero_mul _).symm
  | j :: B => by
    show lenL (appL (consAll j P) (pick P B)) = (len B + 1) * lenL P
    rw [len_app, len_cons, len_pick P B]
    generalize lenL P = a; generalize len B = b; lib_nat

def lensP : List (List Nat) → List Nat
  | [] => []
  | B :: Bs => len B :: lensP Bs

/-- **Size: Π (|B_i| + 1) terms.** -/
theorem len_prodT : ∀ Bs, lenL (prodT Bs) = prodS (lensP Bs)
  | [] => rfl
  | B :: Bs => by
    show lenL (appL (prodT Bs) (pick (prodT Bs) B)) = (len B + 1) * prodS (lensP Bs)
    rw [len_app, len_pick, len_prodT Bs]
    generalize prodS (lensP Bs) = a; generalize len B = b; lib_nat

/-- **AND of block parities as a SYM∘AND circuit.** -/
theorem andpar_sym (Bs : List (List Nat)) (x : Nat → Bool) :
    allEv (cnts x Bs) = !evN (andCnt x (prodT Bs)) := by
  rw [cnt_prodT, ev_prod]; cases allEv (cnts x Bs) <;> rfl

end LibAccMagAndPar

#print axioms LibAccMagAndPar.ev_add2
#print axioms LibAccMagAndPar.ev_mul
#print axioms LibAccMagAndPar.ev_succ
#print axioms LibAccMagAndPar.ev_prod
#print axioms LibAccMagAndPar.cnt_app
#print axioms LibAccMagAndPar.cnt_cons
#print axioms LibAccMagAndPar.cnt_pick
#print axioms LibAccMagAndPar.cnt_prodT
#print axioms LibAccMagAndPar.len_app
#print axioms LibAccMagAndPar.len_cons
#print axioms LibAccMagAndPar.len_pick
#print axioms LibAccMagAndPar.len_prodT
#print axioms LibAccMagAndPar.andpar_sym

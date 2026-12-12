/-
  bsd/SqClassL.lean — T39 (goal G289f, tool): products of square classes over a list of primes, and the n-free
  bits_eq (bsd/BitsEq fixes the primes 2, 3, 73, 97).
    xorL, andL           bitwise xor / and of bit lists
    rearr                (aA)(a′A′) = (xX)((yY)(yY)) from aa′ = x y², AA′ = X Y²
    prodL_mul, clsL_mul  cls β · cls β′ = cls (β ⊕ β′) · cls (β ∧ β′)²
    posL, prodL_ne, clsL_ne    a class over positive primes is nonzero
    xor_allF             allF (xorL bs bs′) = true, equal lengths  ⇒  bs = bs′
    bits_eqL             chkL ps, cls β · P² = cls β′ · Q², P ≠ 0  ⇒  β = β′
  Lean 4 core plus bsd/SqUniqueL, bsd/SqNat, bsd/BitsEq.
-/
import bsd.SqUniqueL
import bsd.SqNat
import bsd.BitsEq

namespace SqClassL
open LibInt SqClass SqUniqueL

def xorL : List Bool → List Bool → List Bool
  | b :: bs, b' :: bs' => xor b b' :: xorL bs bs'
  | [], _ => []
  | _ :: _, [] => []

def andL : List Bool → List Bool → List Bool
  | b :: bs, b' :: bs' => (b && b') :: andL bs bs'
  | [], _ => []
  | _ :: _, [] => []

theorem rearr (a a' A A' x y X Y : Int) (h1 : a * a' = x * (y * y)) (h2 : A * A' = X * (Y * Y)) :
    (a * A) * (a' * A') = (x * X) * ((y * Y) * (y * Y)) :=
  calc (a * A) * (a' * A') = (a * a') * (A * A') := by lib_int
    _ = (x * (y * y)) * (X * (Y * Y)) := by rw [h1, h2]
    _ = (x * X) * ((y * Y) * (y * Y)) := by lib_int

theorem one_mul_one : (1 : Int) * 1 = 1 * (1 * 1) := rfl

theorem prodL_mul : ∀ (ps : List Nat) (bs bs' : List Bool), bs.length = ps.length → bs'.length = ps.length →
    prodL ps bs * prodL ps bs' = prodL ps (xorL bs bs') * (prodL ps (andL bs bs') * prodL ps (andL bs bs'))
  | [], [], [], _, _ => one_mul_one
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | [], [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | p :: ps, b :: bs, b' :: bs', h, h' =>
    rearr _ _ _ _ _ _ _ _ (fb_mul (Int.ofNat p) b b') (prodL_mul ps bs bs' (Nat.succ.inj h) (Nat.succ.inj h'))

theorem clsL_mul (ps : List Nat) (s s' : Bool) (bs bs' : List Bool) (h : bs.length = ps.length)
    (h' : bs'.length = ps.length) :
    clsL s ps bs * clsL s' ps bs'
      = clsL (xor s s') ps (xorL bs bs') * (clsL (s && s') ps (andL bs bs') * clsL (s && s') ps (andL bs bs')) :=
  rearr _ _ _ _ _ _ _ _ (fb_mul (-1) s s') (prodL_mul ps bs bs' h h')

def posL : List Nat → Bool
  | [] => true
  | 0 :: _ => false
  | (_ + 1) :: ps => posL ps

theorem one_ne : (1 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem prodL_ne : ∀ (ps : List Nat) (bs : List Bool), posL ps = true → prodL ps bs ≠ 0
  | [], _, _ => one_ne
  | 0 :: _, _, h => Bool.noConfusion h
  | (_ + 1) :: _, [], _ => one_ne
  | (p + 1) :: ps, b :: bs, h =>
    mul_ne_zero' (fb_ne_zero (Int.ofNat (p + 1)) (fun e => Nat.noConfusion (Int.ofNat.inj e)) b) (prodL_ne ps bs h)

theorem clsL_ne (ps : List Nat) (hp : posL ps = true) (s : Bool) (bs : List Bool) : clsL s ps bs ≠ 0 :=
  mul_ne_zero' (fb_ne_zero (-1) (fun h => Int.noConfusion h) s) (prodL_ne ps bs hp)

theorem xor_allF : ∀ (bs bs' : List Bool), bs.length = bs'.length → allF (xorL bs bs') = true → bs = bs'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | b :: bs, b' :: bs', h, ha => by
    have e1 : b = b' := BitsEq.xor_false b b' (by
      cases e : xor b b' with
      | false => rfl
      | true => exact absurd (and_l ha) (by rw [e]; exact fun h => Bool.noConfusion h))
    have e2 : bs = bs' := xor_allF bs bs' (Nat.succ.inj h) (and_r ha)
    rw [e1, e2]

theorem xorL_len : ∀ (bs bs' : List Bool), bs.length = bs'.length → (xorL bs bs').length = bs.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: bs, _ :: bs', h => congrArg Nat.succ (xorL_len bs bs' (Nat.succ.inj h))

/-- **Equal classes have equal bits** (any certified list of positive primes). -/
theorem bits_eqL (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (s s' : Bool) (bs bs' : List Bool)
    (hl : bs.length = ps.length) (hl' : bs'.length = ps.length) (P Q : Int) (hP : P ≠ 0)
    (h : clsL s ps bs * (P * P) = clsL s' ps bs' * (Q * Q)) : s = s' ∧ bs = bs' := by
  have h1 : (clsL s ps bs * clsL s' ps bs') * (P * P) = (clsL s' ps bs' * Q) * (clsL s' ps bs' * Q) := by
    calc (clsL s ps bs * clsL s' ps bs') * (P * P) = clsL s' ps bs' * (clsL s ps bs * (P * P)) := by lib_int
      _ = clsL s' ps bs' * (clsL s' ps bs' * (Q * Q)) := by rw [h]
      _ = _ := by lib_int
  obtain ⟨m, hm⟩ := SqNat.int_sq_of_mul_sq _ _ _ hP h1
  rw [clsL_mul ps s s' bs bs' hl hl'] at hm
  obtain ⟨m', hm'⟩ := SqNat.int_sq_of_mul_sq _ m _ (clsL_ne ps hp _ _) hm
  have hx : (xorL bs bs').length = ps.length := (xorL_len bs bs' (hl.trans hl'.symm)).trans hl
  obtain ⟨e1, e2⟩ := cls_sqL ps hc _ _ hx m' hm'
  exact ⟨BitsEq.xor_false _ _ e1, xor_allF bs bs' (hl.trans hl'.symm) e2⟩

end SqClassL

#print axioms SqClassL.rearr
#print axioms SqClassL.one_mul_one
#print axioms SqClassL.prodL_mul
#print axioms SqClassL.clsL_mul
#print axioms SqClassL.one_ne
#print axioms SqClassL.prodL_ne
#print axioms SqClassL.clsL_ne
#print axioms SqClassL.xor_allF
#print axioms SqClassL.xorL_len
#print axioms SqClassL.bits_eqL

/-
  bsd/TransStepL.lean — T39 (goal G289f-4b): descent classes over an arbitrary certified list of primes and the chord
  step on E_n with n a parameter (bsd/TransStep fixes n = 42486 and the primes 2, 3, 73, 97).
  A class is a sign s and a bit list bs of length |ps|, with value cqL ps s bs = (−1)^s Π p^b ∈ Q.
    cqL, cqL_ne, cqL_mul      the value, nonzero, product = xor-class · square
    HCn n ps x …              x = cqL β₁·s², x − n = cqL β₂·r²
    third_cqL                 a = cqL β·s², b = cqL γ·t², a·b ≠ 0, a·b·c = w²  ⇒  c = cqL (β ⊕ γ)·T²
    cls3n                     x + n = cqL (β₁ ⊕ β₂)·T²
    bits_of_eqL               castQ (clsL κ·m²) = cqL δ·T², m ≠ 0  ⇒  δ = κ
  Lean 4 core plus bsd/SqClassL, bsd/TransStep, bsd/QModelN.
-/
import bsd.SqClassL
import bsd.TransStep
import bsd.QModelN

namespace TransStepL
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL QModelN

def cqL (ps : List Nat) (s : Bool) (bs : List Bool) : Q := castQ (clsL s ps bs)

theorem cqL_ne (ps : List Nat) (hp : posL ps = true) (s : Bool) (bs : List Bool) : cqL ps s bs ≠ zeroQ :=
  normQ_ne_zero (Nat.succ_pos 0) (clsL_ne ps hp s bs)

theorem cqL_mul (ps : List Nat) (s s' : Bool) (bs bs' : List Bool) (h : bs.length = ps.length)
    (h' : bs'.length = ps.length) :
    ratR.mul (cqL ps s bs) (cqL ps s' bs')
      = ratR.mul (cqL ps (xor s s') (xorL bs bs'))
          (ratR.mul (cqL ps (s && s') (andL bs bs')) (cqL ps (s && s') (andL bs bs'))) :=
  calc ratR.mul (cqL ps s bs) (cqL ps s' bs') = castQ (clsL s ps bs * clsL s' ps bs') := (castQ_mul _ _).symm
    _ = castQ (clsL (xor s s') ps (xorL bs bs')
          * (clsL (s && s') ps (andL bs bs') * clsL (s && s') ps (andL bs bs'))) :=
        congrArg castQ (clsL_mul ps s s' bs bs' h h')
    _ = ratR.mul (cqL ps (xor s s') (xorL bs bs'))
          (castQ (clsL (s && s') ps (andL bs bs') * clsL (s && s') ps (andL bs bs'))) := castQ_mul _ _
    _ = _ := congrArg (ratR.mul (cqL ps (xor s s') (xorL bs bs'))) (castQ_mul _ _)

/-- x = cqL β₁·s², x − n = cqL β₂·r² -/
def HCn (n : Q) (ps : List Nat) (x : Q) (s1 : Bool) (b1 : List Bool) (s2 : Bool) (b2 : List Bool) : Prop :=
  ∃ s r : Q, s ≠ zeroQ ∧ r ≠ zeroQ ∧ x = ratR.mul (cqL ps s1 b1) (ratR.mul s s) ∧
    sub ratR x n = ratR.mul (cqL ps s2 b2) (ratR.mul r r)

/-- the third factor of a square product of two classes -/
theorem third_cqL (ps : List Nat) (s1 s2 : Bool) (b1 b2 : List Bool) (h1 : b1.length = ps.length)
    (h2 : b2.length = ps.length) (a b c sa sb w : Q) (ha : a = ratR.mul (cqL ps s1 b1) (ratR.mul sa sa))
    (hb : b = ratR.mul (cqL ps s2 b2) (ratR.mul sb sb)) (hab : ratR.mul a b ≠ zeroQ)
    (hc : ratR.mul (ratR.mul a b) c = ratR.mul w w) :
    ∃ T : Q, c = ratR.mul (cqL ps (xor s1 s2) (xorL b1 b2)) (ratR.mul T T) := by
  have e := TransCls.third_cls ratR invQ (fun a h => mul_invQ a h) a b c (cqL ps s1 b1) (cqL ps s2 b2) sa sb w
    ha hb hab hc
  refine ⟨ratR.mul (cqL ps (s1 && s2) (andL b1 b2))
    (ratR.mul w (invQ (ratR.mul (ratR.mul (cqL ps s1 b1) (cqL ps s2 b2)) (ratR.mul sa sb)))), ?_⟩
  rw [e, cqL_mul ps s1 s2 b1 b2 h1 h2]; lib_ring

/-- the third coordinate x + n -/
theorem cls3n (n x y : Q) (ps : List Nat) (o : OnEn n x y) (s1 s2 : Bool) (b1 b2 : List Bool)
    (h1 : b1.length = ps.length) (h2 : b2.length = ps.length) (h : HCn n ps x s1 b1 s2 b2) (hx : x ≠ zeroQ)
    (hxn : sub ratR x n ≠ zeroQ) :
    ∃ T : Q, sub ratR x (negQ n) = ratR.mul (cqL ps (xor s1 s2) (xorL b1 b2)) (ratR.mul T T) := by
  obtain ⟨s, r, _, _, hs, hr⟩ := h
  have o' : ratR.mul (ratR.mul x (sub ratR x n)) (sub ratR x (negQ n)) = ratR.mul y y := by
    have o2 : ratR.mul y y = ratR.mul (ratR.mul (sub ratR x zeroQ) (sub ratR x n)) (sub ratR x (negQ n)) := o
    rw [o2, TransStep.sub0]
  exact third_cqL ps s1 s2 b1 b2 h1 h2 x (sub ratR x n) (sub ratR x (negQ n)) s r y hs hr
    (TransStep.mul_ne _ _ hx hxn) o'

theorem bits_of_eqL (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (k d : Bool) (kb db : List Bool)
    (hk : kb.length = ps.length) (hd : db.length = ps.length) (m : Int) (hm : m ≠ 0) (T : Q)
    (h : castQ (clsL k ps kb * (m * m)) = ratR.mul (cqL ps d db) (ratR.mul T T)) : d = k ∧ db = kb := by
  have h2 : ratR.mul (cqL ps d db) (ratR.mul T T)
      = normQ (clsL d ps db * (T.num * T.num)) (1 * (T.den * T.den))
          (mul_pos' (Nat.succ_pos 0) (mul_pos' T.den_pos T.den_pos)) :=
    (congrArg (ratR.mul (cqL ps d db)) (e_yy T)).trans
      (rmul (clsL d ps db) (T.num * T.num) 1 (T.den * T.den) (Nat.succ_pos 0) (mul_pos' T.den_pos T.den_pos))
  have e := (normQ_eq_iff _ _ _ _ _ _).1 (h.trans h2)
  have hq : Int.ofNat T.den ≠ 0 := CopReduce.ofNat_ne_zero T.den_pos
  have hmq : m * Int.ofNat T.den ≠ 0 := fun h0 => by
    cases int_noZD m _ h0 with
    | inl h1 => exact hm h1
    | inr h1 => exact hq h1
  have e2 : clsL k ps kb * ((m * Int.ofNat T.den) * (m * Int.ofNat T.den)) = clsL d ps db * (T.num * T.num) := by
    calc clsL k ps kb * ((m * Int.ofNat T.den) * (m * Int.ofNat T.den))
        = clsL k ps kb * (m * m) * Int.ofNat (1 * (T.den * T.den)) := by lib_int
      _ = clsL d ps db * (T.num * T.num) * Int.ofNat 1 := e
      _ = clsL d ps db * (T.num * T.num) := by lib_int
  obtain ⟨e3, e4⟩ := bits_eqL ps hc hp k d kb db hk hd _ _ hmq e2
  exact ⟨e3.symm, e4.symm⟩

end TransStepL

#print axioms TransStepL.cqL_ne
#print axioms TransStepL.cqL_mul
#print axioms TransStepL.third_cqL
#print axioms TransStepL.cls3n
#print axioms TransStepL.bits_of_eqL

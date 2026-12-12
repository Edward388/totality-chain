/-
  lang/MultInd11 — T51 / G4 (b1) at all n, (pp3) the 11-indicator: **pointwise products of multiplicative functions are
  multiplicative, and ι(n) = [11 ∤ n] is multiplicative**, so σ·ι and (cv Rg C)·ι can be compared by lang/MultExt.
    mul_mult   Mult f, Mult g ⇒ Mult (f·g)
    iota_mult  Mult ι,  ι n = if md 10 n = 0 then 0 else 1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RMult11

namespace MultInd11

open FTAChain DetChain FiniteRecChain ZMod DivSplit ConvMult RMult11

local notation "Z" => LibInt.intR

theorem mul_mult (f g : Nat → Int) (hf : Mult f) (hg : Mult g) : Mult (fun n => (Z).mul (f n) (g n)) :=
  fun a b ha hb hc => by
    show (Z).mul (f (a * b)) (g (a * b)) = (Z).mul ((Z).mul (f a) (g a)) ((Z).mul (f b) (g b))
    rw [hf a b ha hb hc, hg a b ha hb hc]
    lib_ring

def iota (n : Nat) : Int := if md 10 n = 0 then (Z).zero else (Z).one

theorem iota_mult : Mult iota := fun a b _ _ _ => by
  cases Nat.decEq (md 10 a) 0 with
  | isTrue h =>
    have hab : md 10 (a * b) = 0 := by
      rw [md_mul2, h, zmul] <;> rfl
    rw [show iota (a * b) = (Z).zero from ite_pos' _ _ hab, show iota a = (Z).zero from ite_pos' _ _ h]
    lib_ring
  | isFalse h =>
    cases Nat.decEq (md 10 b) 0 with
    | isTrue h' =>
      have hab : md 10 (a * b) = 0 := by
        rw [md_mul2, h'] <;> rfl
      rw [show iota (a * b) = (Z).zero from ite_pos' _ _ hab, show iota b = (Z).zero from ite_pos' _ _ h']
      lib_ring
    | isFalse h' =>
      have hab : ¬ md 10 (a * b) = 0 := by
        rw [md_mul2]
        exact nz11 _ _ (md_lt 10 a) (md_lt 10 b) h h'
      rw [show iota (a * b) = (Z).one from ite_neg' _ _ hab, show iota a = (Z).one from ite_neg' _ _ h,
        show iota b = (Z).one from ite_neg' _ _ h']
      lib_ring

end MultInd11

#print axioms MultInd11.mul_mult
#print axioms MultInd11.iota_mult

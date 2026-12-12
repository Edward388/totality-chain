/-
  lang/KronCand — the value tuple of a factor is among the candidates (Kronecker's factorisation over ℤ, TowerExists
  step T4, number-field route, step K5c). If g h = f and f(x) ≠ 0 at every node x, then (g(x_0), …, g(x_k)) lies in
  the finite product of the signed divisor lists of f(x_0), …, f(x_k).
    abs_nz         f(x) ≠ 0 (zero test) ⇒ |f(x)| = j + 1
    valLists, vals the divisor lists of f at the nodes; the values of g at the nodes
    allIn_vals     g h = f, f nonzero at the nodes ⇒ g(x_i) ∈ sdivs (f(x_i)) for all i
    cand_mem       ⇒ (g(x_0), …, g(x_k)) ∈ prodL (valLists f xs)
  Lean 4 core plus lang/KronEval, lang/KronSDivs and lang/RatFieldT; proofs by hand, no axioms.
-/
import lang.KronEval
import lang.KronSDivs
import lang.RatFieldT

namespace KronCand

open NumField (ZP PEq mulZ)
open LibPoly (ev)
open LibInt (intR)
open RatFieldT (isZI)
open KronSDivs (absI sdivs mem_sdivs prodL AllIn mem_prodL)

/-- a nonzero integer has absolute value j + 1. -/
theorem abs_nz (z : Int) (h : isZI z = false) : ∃ j, absI z = j + 1 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact Bool.noConfusion h
    | succ n => exact ⟨n, rfl⟩
  | negSucc n => exact ⟨n, rfl⟩

/-- the signed divisor lists of the values of f at the nodes. -/
def valLists (f : ZP) : List Int → List (List Int)
  | [] => []
  | x :: xs => sdivs (ev intR f x) :: valLists f xs

/-- the values of g at the nodes. -/
def vals (g : ZP) : List Int → List Int
  | [] => []
  | x :: xs => ev intR g x :: vals g xs

theorem mem_val (g h f : ZP) (e : PEq (mulZ g h) f) (x : Int) (hx : isZI (ev intR f x) = false) :
    List.Mem (ev intR g x) (sdivs (ev intR f x)) :=
  match abs_nz _ hx with
  | ⟨j, hj⟩ => mem_sdivs (ev intR g x) (ev intR h x) (ev intR f x) (KronEval.val_dvd g h f e x).symm j hj

/-- the values of a factor lie in the divisor lists, node by node. -/
theorem allIn_vals (g h f : ZP) (e : PEq (mulZ g h) f) : ∀ xs : List Int,
    (∀ x, List.Mem x xs → isZI (ev intR f x) = false) → AllIn (valLists f xs) (vals g xs)
  | [], _ => rfl
  | x :: xs, hn =>
    ⟨mem_val g h f e x (hn x (List.Mem.head _)),
     allIn_vals g h f e xs (fun y hy => hn y (List.Mem.tail _ hy))⟩

/-- **the value tuple of a factor is a candidate**. -/
theorem cand_mem (g h f : ZP) (e : PEq (mulZ g h) f) (xs : List Int)
    (hn : ∀ x, List.Mem x xs → isZI (ev intR f x) = false) :
    List.Mem (vals g xs) (prodL (valLists f xs)) :=
  mem_prodL _ _ (allIn_vals g h f e xs hn)

end KronCand

#print axioms KronCand.abs_nz
#print axioms KronCand.mem_val
#print axioms KronCand.allIn_vals
#print axioms KronCand.cand_mem

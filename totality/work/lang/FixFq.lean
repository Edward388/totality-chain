/-
  lang/FixFq — the solutions of x^q = x in a field are the elements of any q-element list of solutions
  (LGL P2d-0, T4, Tr23d-2d: the embedding step of the unramified tower). For a field L with a zero test,
  1 ≠ 0 and no zero divisors, q = n + 2, and a list Ls of q distinct elements with y^q = y for every y ∈ Ls,
      x^q = x  ⇒  x ∈ Ls.                                                                        (fix_fq)
  The q + 1 distinct elements x :: Ls would be roots of X^q − X, a nonzero polynomial with q + 1 coefficients
  (LibPoly.roots_lt). Membership is decided by the zero test (find_mem).
    find_mem, fix_fq
  Lean 4 core plus lang/ElemList; proofs by hand (lib_ring), no axioms.
-/
import lang.ElemList

namespace FixFq

open DetChain
open LibPoly (ev AllZ Dist)
open ResEuclid (FieldT)

section field
variable {T : Type} (L : CRing T)

/-- decide whether x lies in a list. -/
theorem find_mem (FL : FieldT L) (h10 : L.one = L.zero → False) (x : T) : ∀ l : List T,
    x ∈ l ∨ (∀ c, c ∈ l → x ≠ c)
  | [] => Or.inr (fun c h => (IrrProd.nil_false c h).elim)
  | c :: l => by
    cases hz : FL.Z.isZ (L.add x (L.neg c)) with
    | true =>
      have h0 := FL.Z.sound _ hz
      have e : x = L.add (L.add x (L.neg c)) c := by lib_ring
      have e2 : x = c := by
        rw [e, h0]
        lib_ring
      rw [e2]
      exact Or.inl (List.Mem.head _)
    | false =>
      have hi := FL.inv_mul _ hz
      have hne : x ≠ c := fun he => by
        rw [he] at hi
        apply h10
        rw [← hi]
        have e : L.add c (L.neg c) = L.zero := by lib_ring
        rw [e]
        lib_ring
      cases find_mem FL h10 x l with
      | inl h => exact Or.inl (List.Mem.tail _ h)
      | inr h => exact Or.inr (fun d hd => by
          cases hd with
          | head => exact hne
          | tail _ hd' => exact h d hd')

/-- **x^q = x ⇒ x ∈ Ls** for a list Ls of q distinct solutions. -/
theorem fix_fq (FL : FieldT L) (h10 : L.one = L.zero → False) (hL : NoZD L) (n : Nat) (Ls : List T)
    (hlen : Ls.length = n + 1 + 1) (hd : Dist Ls) (hs : ∀ y, y ∈ Ls → Frobenius.pw L y (n + 1 + 1) = y)
    (x : T) (hx : Frobenius.pw L x (n + 1 + 1) = x) : x ∈ Ls := by
  cases find_mem L FL h10 x Ls with
  | inl h => exact h
  | inr hn =>
    exfalso
    have hd' : Dist (x :: Ls) := And.intro (fun b hb he => hn b hb he.symm) hd
    have hr : ∀ y, y ∈ x :: Ls → ev L (FixFp.qL L n) y = L.zero := fun y hy => by
      have hm : List.Mem y (x :: Ls) := hy
      cases hm with
      | head =>
        rw [FixFp.ev_qL, hx]
        lib_ring
      | tail _ hy' =>
        rw [FixFp.ev_qL, hs y hy']
        lib_ring
    have hlt := LibPoly.roots_lt L hL (FixFp.qL L n) (x :: Ls) (fun h => FixFp.not_allZ_rep L h10 n h.2.2) hd' hr
    have h1 : (x :: Ls).length = n + 1 + 1 + 1 := congrArg Nat.succ hlen
    have h2 : (FixFp.qL L n).length = n + 1 + 1 + 1 := congrArg (fun m => m + 1 + 1) (FixFp.len_rep L n)
    rw [h1, h2] at hlt
    exact Nat.lt_irrefl _ hlt

end field

end FixFq

#print axioms FixFq.find_mem
#print axioms FixFq.fix_fq

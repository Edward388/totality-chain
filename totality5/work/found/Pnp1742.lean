/-
  T330 piece 1742. found/Pnp1742 -- value lists looked up node by node read alike (route (a)-2, PNP_MAP
  note 91 progress 391, completeness step H6z-3b-6): the checker's predecessor values are
  mapFst (look F L) (the first components of the table values of the predecessor list L), the true ones
  look valT L. Taking the first components commutes with the lookup (mapFst_lookG), and two lookups
  over the same list read alike on the lists below k (ReadEq, Pnp1741) when every node of the list has
  values that read alike (ValRd) and the first node has the same pc (read_look).

  ValRd, mapFst_lookG, nthA_look, read_look.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1741
import found.Pnp752

namespace Found.Pnp1742

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 nthLL)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1741 (ReadEq)

/-- Two values read alike on the lists below k. -/
def ValRd (k : Nat) (a b : Val) : Prop := forall r i, r < k -> nthC (nthLL a.2 r) i = nthC (nthLL b.2 r) i

theorem mapFst_lookG (F : Nat -> V2) : forall L : List Nat, mapFst (look F L) = look (fun u => (F u).1) L
  | [] => rfl
  | u :: L => congrArg (List.cons (F u).1) (mapFst_lookG F L)

theorem nthA_look (G G' : Nat -> Val) (k : Nat) :
    forall (L : List Nat), (forall u, u ∈ L -> ValRd k (G u) (G' u)) ->
      forall t, ValRd k (nthA v0 (look G L) t) (nthA v0 (look G' L) t)
  | [], _, _ => fun _ _ _ => rfl
  | u :: _, h, 0 => h u (List.Mem.head _)
  | _ :: L, h, t + 1 => nthA_look G G' k L (fun u hu => h u (List.Mem.tail _ hu)) t

theorem read_look (G G' : Nat -> Val) (k : Nat) (L : List Nat) (h : forall u, u ∈ L -> ValRd k (G u) (G' u))
    (h0 : (nthA v0 (look G L) 0).1 = (nthA v0 (look G' L) 0).1) : ReadEq k (look G L) (look G' L) :=
  ⟨h0, fun t r i hr => nthA_look G G' k L h t r i hr⟩

end Found.Pnp1742

#print axioms Found.Pnp1742.mapFst_lookG
#print axioms Found.Pnp1742.nthA_look
#print axioms Found.Pnp1742.read_look

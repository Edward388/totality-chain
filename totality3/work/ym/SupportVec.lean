/-
  ym/SupportVec — T45, G16: the support used for the weights (Poly.spP, padded to L links) equals the link-incidence
  support of the plaquette: if the j-th incidence vector is vec LL q and LL.length = L, then
  spP L (Pn.map (vec LL)) j = (vec LL q).map nzb, so depOn transfers (hUq of the Cauchy theorems follows from htd).
  Lean 4 core only, no axioms.
-/
import ym.ZdDegree

namespace SupportVec

open YMChain Closure Factor Seeds Indep Poly ZdLinks ZdDegree

variable {R : Type} {G : Type}

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (List.map f l).length + 1 = l.length + 1; rw [len_map f l]

theorem len_vec (LL : List Lk) (q : Pq) : (vec LL q).length = LL.length := len_map _ LL

theorem spP_vec (L : Nat) (LL : List Lk) (hL : LL.length = L) (Pn : List Pq) (j : Nat) (q : Pq)
    (hq : nthL (Pn.map (vec LL)) j = vec LL q) : spP L (Pn.map (vec LL)) j = (vec LL q).map nzb := by
  unfold spP
  rw [hq]
  exact padB_eq L _ (by rw [len_map, len_vec, hL])

theorem depOn_vec (L : Nat) (LL : List Lk) (hL : LL.length = L) (Pn : List Pq) (j : Nat) (q : Pq)
    (hq : nthL (Pn.map (vec LL)) j = vec LL q) (F : List G → R)
    (h : depOn (spP L (Pn.map (vec LL)) j) F) : depOn ((vec LL q).map nzb) F := by
  rw [← spP_vec L LL hL Pn j q hq]; exact h

end SupportVec

#print axioms SupportVec.spP_vec
#print axioms SupportVec.depOn_vec

/-
  T330 piece 833. found/Pnp833 -- composing circuits with mixed feeds (route (a)-3: each input of
  the second circuit is fed by an original input or by a wire of the first, as in a violation
  circuit whose check reads the constraint index from the inputs and table bits from wires).

  feed oj: input j of C reads oj j, an original input (.inl k) or a wire (.inr w) of the first
  circuit P. compG B oj renames C accordingly and shifts its own wires by B. If every wire feed is
  below the wire count of P, running P and then the renamed C gives the wires of P followed by
  the wires of C on the input j |-> value of oj j (accC_compG, evalC_compG, rdW_compG). Wire feeds
  only (Pnp830) are the case oj j = .inr _.
    * compVG, compG, FeedOK; accC_compG, evalC_compG, rdW_compG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp830

namespace Found.Pnp833

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC len_accC evalC_app)
open Found.Pnp775 (rdW_app_l rdW_app_r)
open Found.Pnp830 (renF ev_renF ev_congr)

def compVG (B : Nat) (oj : Nat -> Sum Nat Nat) : Sum Nat Nat -> Sum Nat Nat
  | .inl j => oj j
  | .inr w => .inr (B + w)

def compG (B : Nat) (oj : Nat -> Sum Nat Nat) (C : Circ) : Circ := C.map (renF (compVG B oj))

def FeedOK (B : Nat) (oj : Nat -> Sum Nat Nat) : Prop := forall j w, oj j = .inr w -> w < B

theorem rdV_feed (x : Nat -> Bool) (vs0 ws : List Bool) (oj : Nat -> Sum Nat Nat) (hoj : FeedOK vs0.length oj)
    (j : Nat) : rdV x (vs0 ++ ws) (oj j) = rdV x vs0 (oj j) := by
  cases e : oj j with
  | inl k => rfl
  | inr w => exact rdW_app_l vs0 ws w (hoj j w e)

theorem accC_compG (x : Nat -> Bool) (vs0 : List Bool) (oj : Nat -> Sum Nat Nat) (hoj : FeedOK vs0.length oj) :
    forall (C : Circ) (ws : List Bool),
      accC x (vs0 ++ ws) (compG vs0.length oj C) = vs0 ++ accC (fun j => rdV x vs0 (oj j)) ws C
  | [], _ => rfl
  | g :: C, ws => by
    show accC x (vs0 ++ ws ++ [evV (rdV x (vs0 ++ ws)) (renF (compVG vs0.length oj) g)]) (compG vs0.length oj C) =
      vs0 ++ accC (fun j => rdV x vs0 (oj j)) (ws ++ [evV (rdV (fun j => rdV x vs0 (oj j)) ws) g]) C
    have e : evV (rdV x (vs0 ++ ws)) (renF (compVG vs0.length oj) g) = evV (rdV (fun j => rdV x vs0 (oj j)) ws) g := by
      rw [ev_renF]
      refine ev_congr _ _ (fun v => ?_) g
      cases v with
      | inl j => exact rdV_feed x vs0 ws oj hoj j
      | inr w => exact rdW_app_r vs0 ws w
    rw [e, Found.Owf140.app_assoc']
    exact accC_compG x vs0 oj hoj C _

theorem len_evalC (x : Nat -> Bool) (P : Circ) : (evalC x P).length = P.length := by
  show (accC x [] P).length = P.length
  rw [len_accC]
  exact Nat.zero_add _

theorem evalC_compG (x : Nat -> Bool) (P C : Circ) (oj : Nat -> Sum Nat Nat) (hoj : FeedOK P.length oj) :
    evalC x (P ++ compG P.length oj C) = evalC x P ++ evalC (fun j => rdV x (evalC x P) (oj j)) C := by
  rw [evalC_app]
  have h2 : FeedOK (evalC x P).length oj := by rw [len_evalC]; exact hoj
  have := accC_compG x (evalC x P) oj h2 C []
  rw [len_evalC, Found.Pnp785.app_nil'] at this
  exact this

theorem rdW_compG (x : Nat -> Bool) (P C : Circ) (oj : Nat -> Sum Nat Nat) (hoj : FeedOK P.length oj) (o : Nat) :
    rdW (evalC x (P ++ compG P.length oj C)) (P.length + o) = rdW (evalC (fun j => rdV x (evalC x P) (oj j)) C) o := by
  rw [evalC_compG x P C oj hoj, ← len_evalC x P]
  exact rdW_app_r _ _ o

end Found.Pnp833

#print axioms Found.Pnp833.rdV_feed
#print axioms Found.Pnp833.accC_compG
#print axioms Found.Pnp833.len_evalC
#print axioms Found.Pnp833.evalC_compG
#print axioms Found.Pnp833.rdW_compG

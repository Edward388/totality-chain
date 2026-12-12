/-
  T330 piece 830. found/Pnp830 -- composing circuits (route (a)-3: feeding the inputs of one circuit
  from wires of another, the step that builds a violation circuit, local check composed with the
  described table, from its two parts).

  renF h renames the variables of a formula, and evaluation follows (ev_renF; ev_congr for
  pointwise equal assignments). compV B oj sends input j of the second circuit to wire oj j of the
  first and its wire w to wire B + w. If the first circuit P has B wires and every oj j is below B,
  running P and then the renamed C gives the wires of P followed by the wires of C run on the input
  j |-> wire oj j of P (evalC_comp); in particular wire B + o of the composite is wire o of C on
  that input (rdW_comp).
    * renF, compV, compC; ev_congr, ev_renF, accC_comp, evalC_comp, rdW_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp679
import found.Pnp775
import found.Owf140
import found.Pnp785

namespace Found.Pnp830

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC len_accC evalC_app)
open Found.Pnp775 (rdW_app_l rdW_app_r)

def renF {A B : Type} (h : A -> B) : FmV A -> FmV B
  | .var v => .var (h v)
  | .cst b => .cst b
  | .neg f => .neg (renF h f)
  | .and f g => .and (renF h f) (renF h g)
  | .or f g => .or (renF h f) (renF h g)

theorem ev_congr {A : Type} (a b : A -> Bool) (hab : forall v, a v = b v) : forall f : FmV A, evV a f = evV b f
  | .var v => hab v
  | .cst _ => rfl
  | .neg f => congrArg (fun z => !z) (ev_congr a b hab f)
  | .and f g => by
    show (evV a f && evV a g) = (evV b f && evV b g)
    rw [ev_congr a b hab f, ev_congr a b hab g]
  | .or f g => by
    show (evV a f || evV a g) = (evV b f || evV b g)
    rw [ev_congr a b hab f, ev_congr a b hab g]

theorem ev_renF {A B : Type} (h : A -> B) (a : B -> Bool) : forall f : FmV A, evV a (renF h f) = evV (fun v => a (h v)) f
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => congrArg (fun z => !z) (ev_renF h a f)
  | .and f g => by
    show (evV a (renF h f) && evV a (renF h g)) = _
    rw [ev_renF h a f, ev_renF h a g]
    rfl
  | .or f g => by
    show (evV a (renF h f) || evV a (renF h g)) = _
    rw [ev_renF h a f, ev_renF h a g]
    rfl

def compV (B : Nat) (oj : Nat -> Nat) : Sum Nat Nat -> Sum Nat Nat
  | .inl j => .inr (oj j)
  | .inr w => .inr (B + w)

def compC (B : Nat) (oj : Nat -> Nat) (C : Circ) : Circ := C.map (renF (compV B oj))

theorem accC_comp (x : Nat -> Bool) (vs0 : List Bool) (oj : Nat -> Nat) (hoj : forall j, oj j < vs0.length) :
    forall (C : Circ) (ws : List Bool),
      accC x (vs0 ++ ws) (compC vs0.length oj C) = vs0 ++ accC (fun j => rdW vs0 (oj j)) ws C
  | [], _ => rfl
  | g :: C, ws => by
    show accC x (vs0 ++ ws ++ [evV (rdV x (vs0 ++ ws)) (renF (compV vs0.length oj) g)]) (compC vs0.length oj C) =
      vs0 ++ accC (fun j => rdW vs0 (oj j)) (ws ++ [evV (rdV (fun j => rdW vs0 (oj j)) ws) g]) C
    have e : evV (rdV x (vs0 ++ ws)) (renF (compV vs0.length oj) g) = evV (rdV (fun j => rdW vs0 (oj j)) ws) g := by
      rw [ev_renF]
      refine ev_congr _ _ (fun v => ?_) g
      cases v with
      | inl j => exact rdW_app_l vs0 ws (oj j) (hoj j)
      | inr w => exact rdW_app_r vs0 ws w
    rw [e, Found.Owf140.app_assoc']
    exact accC_comp x vs0 oj hoj C _

theorem evalC_comp (x : Nat -> Bool) (P C : Circ) (oj : Nat -> Nat) (hoj : forall j, oj j < P.length) :
    evalC x (P ++ compC P.length oj C) = evalC x P ++ evalC (fun j => rdW (evalC x P) (oj j)) C := by
  have hl : (evalC x P).length = P.length := by
    show (accC x [] P).length = P.length
    rw [len_accC]
    exact Nat.zero_add _
  rw [evalC_app]
  have h2 : forall j, oj j < (evalC x P).length := fun j => by rw [hl]; exact hoj j
  have := accC_comp x (evalC x P) oj h2 C []
  rw [hl, Found.Pnp785.app_nil'] at this
  exact this

theorem rdW_comp (x : Nat -> Bool) (P C : Circ) (oj : Nat -> Nat) (hoj : forall j, oj j < P.length) (o : Nat) :
    rdW (evalC x (P ++ compC P.length oj C)) (P.length + o) = rdW (evalC (fun j => rdW (evalC x P) (oj j)) C) o := by
  rw [evalC_comp x P C oj hoj]
  have hl : (evalC x P).length = P.length := by
    show (accC x [] P).length = P.length
    rw [len_accC]
    exact Nat.zero_add _
  rw [← hl]
  exact rdW_app_r _ _ o

end Found.Pnp830

#print axioms Found.Pnp830.ev_congr
#print axioms Found.Pnp830.ev_renF
#print axioms Found.Pnp830.accC_comp
#print axioms Found.Pnp830.evalC_comp
#print axioms Found.Pnp830.rdW_comp

/-
  T330 piece 1123. found/Pnp1123 -- reductions and the symmetry of level inclusions (route (a)-3:
  the co-levels are closed under polynomial-time many-one reductions, from Pnp1105 sig_red on the
  complement; if every language at level k is at co-level k then the two classes coincide, since
  the complement of a co-level language is at level k, hence at co-level k, hence the language
  itself is at level k).

  pi_red, sig_pi_sym, sig_pi_eq.
    * pi_red, sig_pi_sym, sig_pi_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1120
import found.Pnp1105

namespace Found.Pnp1123

open Found.Pnp3 (PE pe)
open Found.Pnp914 (SigK)
open Found.Pnp1086 (sigK_congr)
open Found.Pnp1117 (PiK)
open Found.Pnp1120 (nn)

theorem pi_red (k : Nat) (L : List Bool -> Bool) (h : PiK k L) (g : List Bool -> List Bool) (cg : PE)
    (cfg : Found.Owf219.CompF Found.Pnp267.T g) (lg : forall u, (g u).length <= pe cg u.length) :
    PiK k (fun u => L (g u)) :=
  Found.Pnp1105.sig_red k (fun x => !(L x)) h g cg cfg lg

theorem sig_pi_sym (k : Nat) (h : forall L, SigK k L -> PiK k L) : forall L, PiK k L -> SigK k L := fun L hL => by
  have h1 : PiK k (fun x => !(L x)) := h _ hL
  exact sigK_congr k _ _ h1 (fun x => nn (L x))

theorem sig_pi_eq (k : Nat) (h : forall L, SigK k L -> PiK k L) :
    forall L, (SigK k L -> PiK k L) /\ (PiK k L -> SigK k L) :=
  fun L => ⟨h L, sig_pi_sym k h L⟩

end Found.Pnp1123

#print axioms Found.Pnp1123.pi_red
#print axioms Found.Pnp1123.sig_pi_sym
#print axioms Found.Pnp1123.sig_pi_eq

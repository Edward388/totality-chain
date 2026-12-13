/-
  T330 piece 1128. found/Pnp1128 -- the middle classes under reductions and at the bottom level
  (route (a)-3: DeltaK k is closed under polynomial-time many-one reductions, by Pnp1105 sig_red and
  Pnp1123 pi_red; at level 0 the middle class is exactly the class of languages decided by a
  register machine in polynomial time, since that class is closed under complement, Pnp761).

  delta_red, delta0_of, of_delta0.
    * delta_red, delta0_of, of_delta0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1123

namespace Found.Pnp1128

open Found.Pnp3 (PE pe)
open Found.Owf4 (InPrm)
open Found.Pnp1117 (DeltaK)

theorem delta_red (k : Nat) (L : List Bool -> Bool) (h : DeltaK k L) (g : List Bool -> List Bool) (cg : PE)
    (cfg : Found.Owf219.CompF Found.Pnp267.T g) (lg : forall u, (g u).length <= pe cg u.length) :
    DeltaK k (fun u => L (g u)) :=
  ⟨Found.Pnp1105.sig_red k L h.1 g cg cfg lg, Found.Pnp1123.pi_red k L h.2 g cg cfg lg⟩

theorem delta0_of (L : List Bool -> Bool) (h : InPrm L) : DeltaK 0 L :=
  ⟨h, Found.Pnp761.p_compl L h⟩

theorem of_delta0 (L : List Bool -> Bool) (h : DeltaK 0 L) : InPrm L := h.1

end Found.Pnp1128

#print axioms Found.Pnp1128.delta_red
#print axioms Found.Pnp1128.delta0_of
#print axioms Found.Pnp1128.of_delta0

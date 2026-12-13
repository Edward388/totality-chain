/-
  T330 piece 1108. found/Pnp1108 -- a closed second level holds hard languages (route (a)-3: if the
  second level SigK 2 is closed under complement, the hard level-3 language of Kannan's argument
  (Pnp1038.sig3_hard) collapses into SigK 2 by Pnp1102.collapse_up; so for every size bound e some
  language of SigK 2 has no circuits of size e, and if moreover every language of SigK 2 had them,
  SigK 2 is not closed under complement).

  sig2_hard, sig2_not_closed.
    * sig2_hard, sig2_not_closed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1105
import found.Pnp1096

namespace Found.Pnp1108

open Found.Pnp3 (PE)
open Found.Pnp914 (SigK)

theorem sig2_hard (hc : forall L, SigK 2 L -> SigK 2 (fun x => !(L x))) (e : PE) :
    Exists fun L => SigK 2 L /\ (Found.Pnp1038.SmallE e L -> False) :=
  match Found.Pnp1038.sig3_hard e with
  | ⟨L, h3, hn⟩ => ⟨L, Found.Pnp1102.collapse_up 1 hc 1 L h3, hn⟩

theorem sig2_not_closed (e : PE) (hs : forall L, SigK 2 L -> Found.Pnp1038.SmallE e L) :
    (forall L, SigK 2 L -> SigK 2 (fun x => !(L x))) -> False :=
  fun hc => match sig2_hard hc e with
    | ⟨L, h2, hn⟩ => hn (hs L h2)

end Found.Pnp1108

#print axioms Found.Pnp1108.sig2_hard
#print axioms Found.Pnp1108.sig2_not_closed

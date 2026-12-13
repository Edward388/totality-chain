/-
  T330 piece 1083. found/Pnp1083 -- Kannan's theorem for register machines without a case split
  (route (a)-3: the negative form needs no excluded middle. If every SigK 2 language had circuits
  of encoding length pe e n, then so would every NP_RM language (np_sig2, Pnp1080); the
  Karp--Lipton collapse (Pnp1077) would put the third-level hard language of Pnp1038 at the second
  level, which then has such circuits -- a contradiction. So "not every SigK 2 language is SmallE e"
  holds with no hypothesis; kannan_rm2 of Pnp1080 is the positive form, which needs the case split).

  kannan_neg: the negative form.
    * kannan_neg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1080

namespace Found.Pnp1083

open Found.Pnp3 (PE)
open Found.Pnp914 (SigK)
open Found.Pnp1038 (SmallE)

theorem kannan_neg (e : PE) (h : forall L, SigK 2 L -> SmallE e L) : False :=
  match Found.Pnp1038.sig3_hard e with
  | ⟨H, h3, hn⟩ =>
    hn (h H (Found.Pnp1077.kl_sig3 e (fun L hL => h L (Found.Pnp1080.np_sig2 L hL)) H h3))

end Found.Pnp1083

#print axioms Found.Pnp1083.kannan_neg

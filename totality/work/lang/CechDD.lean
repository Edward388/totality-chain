/-
  lang/CechDD — LGL Shimura step, piece E3 (the list coboundary of lang/CechHpN is a differential). For the Čech
  coboundary with cleared denominators, (δx)(i :: I) = P_i x(I) − (δ x(i :: −))(I), (δx)([]) = 0:
      δ(c x − y) = c δx − δy                                                    (dlt_lin)
      δ(δ x) = 0                                                                (dd_zero)
  so (cochains, δ) is a complex, and with lang/CechHpN (h δ + δ h = id) it is exact: Čech cohomology of the
  structure sheaf on a finite basic cover is that of a point.
    dlt_lin, dd_zero
  Lean 4 core plus lang/CechHpN; proofs by hand (lib_ring), no axioms.
-/
import lang.CechHpN

namespace CechDD

open DetChain LibRing CechHpN

section
variable {R : Type} (K : CRing R)

/-- **δ is linear.** -/
theorem dlt_lin (P : Nat → R) (c : R) : ∀ (I : List Nat) (x y : List Nat → R),
    dlt K P (fun J => K.add (K.mul c (x J)) (K.neg (y J))) I = K.add (K.mul c (dlt K P x I)) (K.neg (dlt K P y I))
  | [], _, _ => by
    show K.zero = K.add (K.mul c K.zero) (K.neg K.zero)
    lib_ring
  | i :: I, x, y => by
    show K.add (K.mul (P i) (K.add (K.mul c (x I)) (K.neg (y I))))
        (K.neg (dlt K P (fun J => K.add (K.mul c (x (i :: J))) (K.neg (y (i :: J)))) I))
      = K.add (K.mul c (K.add (K.mul (P i) (x I)) (K.neg (dlt K P (fun J => x (i :: J)) I))))
        (K.neg (K.add (K.mul (P i) (y I)) (K.neg (dlt K P (fun J => y (i :: J)) I))))
    rw [dlt_lin P c I (fun J => x (i :: J)) (fun J => y (i :: J))]
    lib_ring

/-- **δ δ = 0.** -/
theorem dd_zero (P : Nat → R) : ∀ (I : List Nat) (x : List Nat → R), dlt K P (dlt K P x) I = K.zero
  | [], _ => rfl
  | i :: I, x => by
    have e1 : dlt K P (fun J => dlt K P x (i :: J)) I
        = K.add (K.mul (P i) (dlt K P x I)) (K.neg (dlt K P (dlt K P (fun J => x (i :: J))) I)) :=
      (dlt_ext K P I (fun J => dlt K P x (i :: J))
        (fun J => K.add (K.mul (P i) (x J)) (K.neg (dlt K P (fun J' => x (i :: J')) J))) (fun _ => rfl)).trans
        (dlt_lin K P (P i) I x (dlt K P (fun J' => x (i :: J'))))
    show K.add (K.mul (P i) (dlt K P x I)) (K.neg (dlt K P (fun J => dlt K P x (i :: J)) I)) = K.zero
    rw [e1, dd_zero P I (fun J => x (i :: J))]
    lib_ring

end

end CechDD

#print axioms CechDD.dlt_lin
#print axioms CechDD.dd_zero

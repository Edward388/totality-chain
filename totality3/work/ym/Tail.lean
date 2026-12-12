/-
  ym/Tail — T45, cycle 31 (Lad1, ℤ₂, any dimension): from C_W to a pure counting sum.

    bdS P A          Σ_{q ∈ A} q (the boundary of the plaquette set A, as link multiplicities)
    term_eq          term n P A = [n + ∂A even] · t^|A|
    pw_tail          0 ≤ u ≤ 1, m ≤ k:  (u x)^k ≤ u^m x^k
    CW_tail          if every A with ∂A = W has |A| ≥ m (m = the area of W), then with t = u x
                       C_W(t) ≤ u^m · D_W(x),   D_W(x) = Σ_{A = cl A} x^|A|
  With Factor.factor: ⟨W⟩ ≤ u^Area · D_W(x). D_W(x) counts loop-connected plaquette sets with weight x; it grows with
  the lattice but (next) is bounded by (1 + y)^(number of plaquettes touching W) once x(1 + y)^D ≤ y, D the number of
  plaquettes touching a given one — that bound is uniform in the volume and gives the area law with rate −ln u.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Factor
import ym.GKS2

namespace Tail

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor

variable {R : Type} (K : DetChain.CRing R)

def bdS : List (List Nat) → List Bool → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | q :: P, true :: A => zadd q (bdS P A)
  | _ :: P, false :: A => bdS P A

theorem term_eq (t : R) : ∀ (P : List (List Nat)) (n : List Nat) (A : List Bool), A.length = P.length →
    MaskSum.term K t n P A = (if evenAll (zadd n (bdS P A)) = true then pwR K t (cnt A) else K.zero)
  | [], n, A, _ => by
    show (if evenAll n = true then K.one else K.zero) = (if evenAll (zadd n []) = true then pwR K t (cnt A) else K.zero)
    have e : cnt A = 0 := by
      cases A with
      | nil => rfl
      | cons _ _ => exact absurd ‹_› Nat.noConfusion
    rw [e, AreaLower.zadd_nil]
    rfl
  | _ :: _, _, [], h => absurd h Nat.noConfusion
  | q :: P, n, true :: A, h => by
    show K.mul t (MaskSum.term K t (zadd n q) P A)
      = (if evenAll (zadd n (zadd q (bdS P A))) = true then K.mul (pwR K t (cnt A)) t else K.zero)
    rw [term_eq t P (zadd n q) A (Nat.succ.inj h), ← Decouple.zadd_assoc]
    cases evenAll (zadd (zadd n q) (bdS P A))
    · exact DetChain.mul_zero K t
    · exact K.mul_comm _ _
  | _ :: P, n, false :: A, h => term_eq t P n A (Nat.succ.inj h)

variable (O : ORing K)

theorem pw_le_one (h1 : O.le K.zero K.one) (u : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one) :
    ∀ j, O.le (pwR K u j) K.one
  | 0 => O.le_refl _
  | j + 1 => by
    have a := O.mul_le_mul_right _ _ _ (pw_le_one h1 u hu0 hu1 j) hu0
    rw [K.one_mul] at a
    exact O.le_trans _ _ _ a hu1

theorem pw_tail (h1 : O.le K.zero K.one) (u x : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x)
    (m k : Nat) (hmk : m ≤ k) : O.le (pwR K (K.mul u x) k) (K.mul (pwR K u m) (pwR K x k)) := by
  rw [GKS2.pwR_mul]
  refine O.mul_le_mul_right _ _ _ ?_ (AreaLower.pw_nn K O x hx h1 k)
  obtain ⟨j, e⟩ := Nat.le.dest hmk
  rw [← e, pwR_add]
  have a := O.mul_le_mul_right _ _ _ (pw_le_one K O h1 u hu0 hu1 j) (AreaLower.pw_nn K O u hu0 h1 m)
  rw [K.one_mul, K.mul_comm] at a
  exact a

/-- The loop-connected sum with weight `x` per plaquette. -/
def DW (x : R) (n : List Nat) (P : List (List Nat)) : R :=
  sumK K (fun A => if Closure.cl (V n P) P.length A = A then pwR K x (cnt A) else K.zero) (bools P.length)

/-- **Area tail**: `C_W(u x) ≤ u^m · D_W(x)` when every surface spanning `W` has at least `m` plaquettes. -/
theorem CW_tail (h1 : O.le K.zero K.one) (u x : R) (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x)
    (n : List Nat) (P : List (List Nat)) (m : Nat)
    (hm : ∀ A : List Bool, A.length = P.length → evenAll (zadd n (bdS P A)) = true → m ≤ cnt A) :
    O.le (CW K (K.mul u x) n P) (K.mul (pwR K u m) (DW K x n P)) := by
  show O.le (sumK K _ (bools P.length)) (K.mul (pwR K u m) (sumK K _ (bools P.length)))
  rw [mul_sumK]
  refine MaskSum.sumK_le K O _ _ (bools P.length) (fun A hA => ?_)
  have hl := ChangeVar2D.mem_bools_len P.length A hA
  by_cases e : Closure.cl (V n P) P.length A = A
  · rw [ip e, ip e, term_eq K _ P n A hl]
    cases hev : evenAll (zadd n (bdS P A))
    · show O.le K.zero (K.mul (pwR K u m) (pwR K x (cnt A)))
      exact O.mul_nonneg _ _ (AreaLower.pw_nn K O u hu0 h1 m) (AreaLower.pw_nn K O x hx h1 _)
    · exact pw_tail K O h1 u x hu0 hu1 hx m (cnt A) (hm A hl hev)
  · rw [ineg e, ineg e, DetChain.mul_zero]
    exact O.le_refl _

end Tail

#print axioms Tail.term_eq
#print axioms Tail.pw_le_one
#print axioms Tail.pw_tail
#print axioms Tail.CW_tail

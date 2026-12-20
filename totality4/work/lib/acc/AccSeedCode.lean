/-
  lib/acc/AccSeedCode.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, C2b): the seed coefficients computed
  on Nat codes with the operation tables only (AccFieldTable addI/mulI; AccFieldBits puts them on one Bool line).
    pwC, castC, trcC        powers, n·1 and the trace Tr_E on codes;  pw_code, cast_code, trc_code: each is enc of the
                            field value
    beq_enc                 Nat.beq (enc a) (enc b) = decide (a = b)
    idxC, coefC, vecC, vecsC   the search for a residue, the coefficient, the coefficient vector and the vector list on
                            codes;  coef_code, vec_code, vecs_code: equal to coef, vecA, vecsT of AccFqVec/AccFqOr on the
                            encoded seeds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldBits

namespace LibAccSeedCode
open DetChain LibRing LibKumTower LibAccFieldTable LibASFrob LibAccFqVec LibAccFqOr LibAccFqRounds

section Field
variable {R : Type} (F : FFData R)

def zeroC : Nat := enc F F.K.zero
def oneC : Nat := enc F F.K.one

/-- powers on codes. -/
def pwC (i : Nat) : Nat → Nat
  | 0 => oneC F
  | n + 1 => mulI F (pwC i n) i

/-- n · 1 on codes. -/
def castC : Nat → Nat
  | 0 => zeroC F
  | n + 1 => addI F (oneC F) (castC n)

/-- the trace on codes. -/
def trcC (p1 c : Nat) : Nat → Nat
  | 0 => zeroC F
  | e + 1 => addI F c (pwC F (trcC p1 c e) (p1 + 1))

theorem pw_code (i : Nat) : ∀ n, pwC F i n = enc F (pw F.K (dec F i) n)
  | 0 => rfl
  | n + 1 => by
    show enc F (F.K.mul (dec F (pwC F i n)) (dec F i)) = enc F (F.K.mul (pw F.K (dec F i) n) (dec F i))
    rw [pw_code i n, dec_enc]

theorem cast_code : ∀ n, castC F n = enc F (castN F.K n)
  | 0 => rfl
  | n + 1 => by
    show enc F (F.K.add (dec F (oneC F)) (dec F (castC F n))) = enc F (F.K.add F.K.one (castN F.K n))
    rw [cast_code n, oneC, dec_enc, dec_enc]

theorem trc_code (p1 c : Nat) : ∀ e, trcC F p1 c e = enc F (trc F.K p1 (dec F c) e)
  | 0 => rfl
  | e + 1 => by
    show enc F (F.K.add (dec F c) (dec F (pwC F (trcC F p1 c e) (p1 + 1)))) =
      enc F (F.K.add (dec F c) (pw F.K (trc F.K p1 (dec F c) e) (p1 + 1)))
    rw [pw_code, trc_code p1 c e, dec_enc, dec_enc]

theorem beq_enc (a b : R) : Nat.beq (enc F a) (enc F b) = @decide (a = b) (F.dec a b) := by
  cases hdc : @decide (a = b) (F.dec a b) with
  | true =>
    have h : a = b := @of_decide_eq_true _ (F.dec a b) hdc
    rw [h]
    exact LibAccMixedSeeds.beq_self (enc F b)
  | false =>
    have h : ¬ a = b := @of_decide_eq_false _ (F.dec a b) hdc
    cases hb : Nat.beq (enc F a) (enc F b) with
    | false => rfl
    | true =>
      have e := LibAccMixedSeeds.eq_of_beq _ _ hb
      exact absurd ((dec_enc F a).symm.trans ((congrArg (dec F) e).trans (dec_enc F b))) h

/-- the residue search on codes. -/
def idxC (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (Nat.beq (castC F n) t) n (idxC t n)

theorem idx_code (t : R) : ∀ n, idxC F (enc F t) n = @idxA R F.dec F.K t n
  | 0 => rfl
  | n + 1 => by
    show cond (Nat.beq (castC F n) (enc F t)) n (idxC F (enc F t) n) =
      cond (@decide (castN F.K n = t) (F.dec _ _)) n (@idxA R F.dec F.K t n)
    rw [cast_code, beq_enc, idx_code t n]

/-- the coefficient on codes. -/
def coefC (k E x y i : Nat) : Nat := idxC F (trcC F k (mulI F y (pwC F x i)) E) (k + 1)

theorem coef_code (k E : Nat) (x y : R) (i : Nat) :
    coefC F k E (enc F x) (enc F y) i = @coef R F.dec F.K k E x y i := by
  show idxC F (trcC F k (mulI F (enc F y) (pwC F (enc F x) i)) E) (k + 1) = _
  rw [trc_code]
  show idxC F (enc F (trc F.K k (dec F (enc F (F.K.mul (dec F (enc F y)) (dec F (pwC F (enc F x) i))))) E)) (k + 1) = _
  rw [pw_code, dec_enc, dec_enc, dec_enc, dec_enc, idx_code]
  rfl

/-- the coefficient vector on codes. -/
def vecC (k E x y : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => coefC F k E x y i :: vecC k E x y (i + 1) n

theorem vec_code (k E : Nat) (x y : R) : ∀ i n, vecC F k E (enc F x) (enc F y) i n = @vecA R F.dec F.K k E x y i n
  | _, 0 => rfl
  | i, n + 1 => by
    show coefC F k E (enc F x) (enc F y) i :: vecC F k E (enc F x) (enc F y) (i + 1) n = _
    rw [coef_code, vec_code k E x y (i + 1) n]
    rfl

/-- the vector list on code pairs. -/
def vecsC (k E n : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | pr :: τ => vecC F k E pr.1 pr.2 0 n :: vecsC k E n τ

/-- a seed pair as codes. -/
def encP (pr : R × R) : Nat × Nat := (enc F pr.1, enc F pr.2)

theorem vecs_code (k E n : Nat) : ∀ τ : List (R × R), vecsC F k E n (mapL (encP F) τ) = @vecsT R F.dec F.K k E n τ
  | [] => rfl
  | pr :: τ => by
    show vecC F k E (enc F pr.1) (enc F pr.2) 0 n :: vecsC F k E n (mapL (encP F) τ) = _
    rw [vec_code, vecs_code k E n τ]
    rfl

end Field

end LibAccSeedCode

#print axioms LibAccSeedCode.pw_code
#print axioms LibAccSeedCode.cast_code
#print axioms LibAccSeedCode.trc_code
#print axioms LibAccSeedCode.beq_enc
#print axioms LibAccSeedCode.idx_code
#print axioms LibAccSeedCode.coef_code
#print axioms LibAccSeedCode.vec_code
#print axioms LibAccSeedCode.vecs_code
